// A two-phase (Kociemba) Rubik's Cube solver, written for this entry. Version 2.
//
// Like the classic two-phase method, phase 1 brings the cube into the subgroup
// G1 = <U, D, R2, F2, L2, B2> (orientations zero, middle-layer edges in the middle
// layer) and phase 2 finishes inside G1; both phases are IDA* searches over
// coordinates, guided by BFS pruning tables (slice x twist, slice x flip and
// twist x flip for phase 1; corner-permutation x slice-permutation and
// edge-permutation x slice-permutation for phase 2).
//
// The improvement over a plain two-phase solver is that the search runs in six
// frames: the cube conjugated by the three whole-cube rotations that move the
// U/D axis onto each of the three axes (conjugation = rotate the facelet string
// and rename the colours by the same rotation, so the centres stay home), each
// in both directions (the cube and its inverse). The two-phase split of a cube
// differs a lot between frames, so the shortest of the six is usually several
// moves below any single frame's. A first pass over all frames takes a quick
// incumbent, then the driver attacks length targets one below the incumbent,
// frame by frame, until a fixed node budget (never the clock) runs out, so
// every run is byte-for-byte deterministic.
//
// The cube's move definition is the competition subject's, as published in the
// kit's generator/subject/cube.mjs (itself cubejs's cubie model, MIT).
// Everything else - coordinates, tables, conjugation, search - is this entry's
// own code. Tables are built at startup; nothing is read from disk besides the
// instances, and no clock is consulted anywhere.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const DEBUG = false;

// ---------------------------------------------------------------------------
// Cubie model. A cube is four arrays: cp[8], co[8], ep[12], eo[12].
// Corners: URF UFL ULB UBR DFR DLF DBL DRB. Edges: UR UF UL UB DR DF DL DB FR FL BL BR.
// ---------------------------------------------------------------------------

const FACES = 'URFDLB';

// The six clockwise quarter turns as (cp, co, ep, eo) - the subject's move definition.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// The 18 moves (face * 3 + power, power 0/1/2 = quarter / half / counter-quarter).
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let cur = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  for (let p = 0; p < 3; p++) {
    cur = multiply(cur, BASIC[f]);
    MOVES.push(cur);
  }
}

function multiply(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const j = b.cp[i]; cp[i] = a.cp[j]; co[i] = (a.co[j] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = b.ep[i]; ep[i] = a.ep[j]; eo[i] = (a.eo[j] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

function cloneCube(c) { return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() }; }

function applyInPlace(c, m) {
  const r = multiply(c, m);
  c.cp = r.cp; c.co = r.co; c.ep = r.ep; c.eo = r.eo;
  return c;
}

function identityCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}

function isSolvedCube(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Facelet string -> cubie cube (the subject's facelet layout).
const fIdx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fIdx('U', 9), fIdx('R', 1), fIdx('F', 3)], [fIdx('U', 7), fIdx('F', 1), fIdx('L', 3)],
  [fIdx('U', 1), fIdx('L', 1), fIdx('B', 3)], [fIdx('U', 3), fIdx('B', 1), fIdx('R', 3)],
  [fIdx('D', 3), fIdx('F', 9), fIdx('R', 7)], [fIdx('D', 1), fIdx('L', 9), fIdx('F', 7)],
  [fIdx('D', 7), fIdx('B', 9), fIdx('L', 7)], [fIdx('D', 9), fIdx('R', 9), fIdx('B', 7)],
];
const EDGE_FACELET = [
  [fIdx('U', 6), fIdx('R', 2)], [fIdx('U', 8), fIdx('F', 2)], [fIdx('U', 4), fIdx('L', 2)], [fIdx('U', 2), fIdx('B', 2)],
  [fIdx('D', 6), fIdx('R', 8)], [fIdx('D', 2), fIdx('F', 8)], [fIdx('D', 4), fIdx('L', 8)], [fIdx('D', 8), fIdx('B', 8)],
  [fIdx('F', 6), fIdx('R', 4)], [fIdx('F', 4), fIdx('L', 6)], [fIdx('B', 6), fIdx('L', 4)], [fIdx('B', 4), fIdx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  const c = identityCube();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// ---------------------------------------------------------------------------
// Whole-cube rotations, for the multi-axis frames. Each facelet is given a 3D
// position and an outward normal from the facelet tables above (x = R, y = U,
// z = F). A frame rotation R acts on a facelet string in two steps: move every
// sticker by R (position and normal), then rename every colour by R (the face
// whose direction R sends it to). The result is the conjugated cube, a legal
// state with the centres home; a solution found for it maps back by sending
// each move's face f to the face g with R(dir g) = dir f, powers unchanged.
// ---------------------------------------------------------------------------

const FACE_DIR = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]]; // U R F D L B
const CORNER_POS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
const EDGE_POS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];

const ROTS = [
  (v) => v,                   // U/D axis stays the phase-1 axis
  (v) => [v[1], -v[0], v[2]], // U/D axis -> R/L axis
  (v) => [v[0], -v[2], v[1]], // U/D axis -> F/B axis
];

const FRAMES = (() => {
  const key = (p, n) => p.join(',') + '|' + n.join(',');
  const geo = new Map();
  for (let i = 0; i < 8; i++) for (const idx of CORNER_FACELET[i]) geo.set(key(CORNER_POS[i], FACE_DIR[Math.floor(idx / 9)]), idx);
  for (let i = 0; i < 12; i++) for (const idx of EDGE_FACELET[i]) geo.set(key(EDGE_POS[i], FACE_DIR[Math.floor(idx / 9)]), idx);
  for (let f = 0; f < 6; f++) geo.set(key(FACE_DIR[f], FACE_DIR[f]), 9 * f + 4);
  const inv = new Array(54);
  for (const [k, idx] of geo) { const [p, n] = k.split('|').map((s) => s.split(',').map(Number)); inv[idx] = [p, n]; }
  return ROTS.map((R) => {
    const perm = new Array(54); // perm[target] = source
    for (let idx = 0; idx < 54; idx++) { const [p, n] = inv[idx]; perm[geo.get(key(R(p), R(n)))] = idx; }
    const color = new Array(54); // per character code: colour rename under R
    for (let f = 0; f < 6; f++) {
      const d = R(FACE_DIR[f]);
      for (let g = 0; g < 6; g++) if (FACE_DIR[g][0] === d[0] && FACE_DIR[g][1] === d[1] && FACE_DIR[g][2] === d[2]) color[FACES.charCodeAt(f)] = FACES[g];
    }
    const faceMap = new Array(6); // rotated-frame face -> original face
    for (let g = 0; g < 6; g++) {
      const d = R(FACE_DIR[g]);
      for (let f = 0; f < 6; f++) if (FACE_DIR[f][0] === d[0] && FACE_DIR[f][1] === d[1] && FACE_DIR[f][2] === d[2]) faceMap[f] = g;
    }
    return { perm, color, faceMap };
  });
})();

function conjugateString(s, frame) {
  let out = '';
  for (let t = 0; t < 54; t++) out += frame.color[s.charCodeAt(frame.perm[t])];
  return out;
}

// The inverse cube: solving it and inverting the solution solves the original.
function invertCube(c) {
  const inv = identityCube();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}
function invertMoves(sol) {
  const out = [];
  for (let i = sol.length - 1; i >= 0; i--) {
    const m = sol[i], p = m % 3;
    out.push(m - p + (p === 1 ? 1 : 2 - p));
  }
  return out;
}

// Merge adjacent turns of the same face (powers add mod 4); only ever shortens.
function mergeMoves(sol) {
  const stack = [];
  for (const m of sol) {
    const face = Math.floor(m / 3), pow = [1, 2, 3][m % 3];
    const top = stack[stack.length - 1];
    if (top !== undefined && Math.floor(top / 3) === face) {
      stack.pop();
      const sum = ([1, 2, 3][top % 3] + pow) % 4;
      if (sum !== 0) stack.push(face * 3 + [0, 0, 1, 2][sum]);
    } else stack.push(m);
  }
  return stack;
}

// ---------------------------------------------------------------------------
// Coordinates.
// ---------------------------------------------------------------------------

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) { BINOM.push([]); for (let k = 0; k <= 12; k++) BINOM[n].push(k === 0 ? 1 : n === 0 ? 0 : k > n ? 0 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]); }

function twistCoord(c) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; }
function flipCoord(c) { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + c.eo[i]; return t; }
function sliceCoord(c) {
  let rank = 0, k = 0;
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) { k++; rank += BINOM[i][k]; }
  return rank;
}
const SLICE_SOLVED = 494; // positions {8,9,10,11}

function permRank(p) {
  const n = p.length; let rank = 0;
  for (let i = 0; i < n; i++) { let cnt = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++; rank += cnt * FACT[n - 1 - i]; }
  return rank;
}
function permUnrank(rank, n, base) {
  const avail = []; for (let i = 0; i < n; i++) avail.push(base + i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const idx = Math.floor(rank / f); rank -= idx * f; p[i] = avail.splice(idx, 1)[0]; }
  return p;
}
function slicePositions(rank) {
  const pos = new Array(4);
  for (let k = 4; k >= 1; k--) {
    let p = k - 1; while (BINOM[p + 1][k] <= rank) p++;
    pos[k - 1] = p; rank -= BINOM[p][k];
  }
  return pos;
}

// ---------------------------------------------------------------------------
// Move tables over coordinates, built from representative cubies.
// ---------------------------------------------------------------------------

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_PERM = 40320, N_SLICEPERM = 24;
// Phase 2 moves, as indices into MOVES: U U2 U' D D2 D' R2 F2 L2 B2.
const P2 = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const P2_FACE = [0, 0, 0, 3, 3, 3, 1, 2, 4, 5];

function buildMoveTables() {
  const twistMove = new Uint16Array(N_TWIST * 18);
  const flipMove = new Uint16Array(N_FLIP * 18);
  const sliceMove = new Uint16Array(N_SLICE * 18);
  const cornerMove = new Uint16Array(N_PERM * 10);
  const edgeMove = new Uint16Array(N_PERM * 10);
  const slicePermMove = new Uint8Array(N_SLICEPERM * 10);

  for (let t = 0; t < N_TWIST; t++) {
    const c = identityCube(); let x = t, sum = 0;
    for (let i = 6; i >= 0; i--) { c.co[i] = x % 3; sum += c.co[i]; x = Math.floor(x / 3); }
    c.co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) twistMove[t * 18 + m] = twistCoord(applyInPlace(cloneCube(c), MOVES[m]));
  }
  for (let t = 0; t < N_FLIP; t++) {
    const c = identityCube(); let sum = 0;
    for (let i = 0; i < 11; i++) { c.eo[i] = (t >> (10 - i)) & 1; sum += c.eo[i]; }
    c.eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) flipMove[t * 18 + m] = flipCoord(applyInPlace(cloneCube(c), MOVES[m]));
  }
  for (let t = 0; t < N_SLICE; t++) {
    const pos = slicePositions(t);
    const c = identityCube(); const ep = new Array(12); let si = 0, oi = 0;
    const isPos = new Set(pos);
    for (let i = 0; i < 12; i++) ep[i] = isPos.has(i) ? 8 + si++ : oi++;
    c.ep = ep;
    for (let m = 0; m < 18; m++) sliceMove[t * 18 + m] = sliceCoord(applyInPlace(cloneCube(c), MOVES[m]));
  }
  for (let r = 0; r < N_PERM; r++) {
    const cp = permUnrank(r, 8, 0);
    const c1 = identityCube(); c1.cp = cp.slice();
    for (let k = 0; k < 10; k++) cornerMove[r * 10 + k] = permRank(applyInPlace(cloneCube(c1), MOVES[P2[k]]).cp);
    const ep8 = permUnrank(r, 8, 0);
    const c2 = identityCube(); c2.ep = [...ep8, 8, 9, 10, 11];
    for (let k = 0; k < 10; k++) { const after = applyInPlace(cloneCube(c2), MOVES[P2[k]]); edgeMove[r * 10 + k] = permRank(after.ep.slice(0, 8)); }
  }
  for (let r = 0; r < N_SLICEPERM; r++) {
    const sp = permUnrank(r, 4, 8);
    const c = identityCube(); c.ep = [0, 1, 2, 3, 4, 5, 6, 7, ...sp];
    for (let k = 0; k < 10; k++) { const after = applyInPlace(cloneCube(c), MOVES[P2[k]]); slicePermMove[r * 10 + k] = permRank(after.ep.slice(8).map((v) => v - 8)); }
  }
  return { twistMove, flipMove, sliceMove, cornerMove, edgeMove, slicePermMove };
}

// ---------------------------------------------------------------------------
// Pruning tables: BFS distances in projected coordinate spaces.
// ---------------------------------------------------------------------------

function bfsPrune(size, start, step) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  dist[start] = 0; queue[tail++] = start;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur] + 1;
    step(cur, (next) => { if (dist[next] === 255) { dist[next] = d; queue[tail++] = next; } });
  }
  return dist;
}

function buildPruning(T) {
  const pruneTS = bfsPrune(N_SLICE * N_TWIST, SLICE_SOLVED * N_TWIST + 0, (cur, emit) => {
    const slice = Math.floor(cur / N_TWIST), twist = cur % N_TWIST;
    for (let m = 0; m < 18; m++) emit(T.sliceMove[slice * 18 + m] * N_TWIST + T.twistMove[twist * 18 + m]);
  });
  const pruneFS = bfsPrune(N_SLICE * N_FLIP, SLICE_SOLVED * N_FLIP + 0, (cur, emit) => {
    const slice = Math.floor(cur / N_FLIP), flip = cur % N_FLIP;
    for (let m = 0; m < 18; m++) emit(T.sliceMove[slice * 18 + m] * N_FLIP + T.flipMove[flip * 18 + m]);
  });
  // Twist x flip: orientation-only lower bound, independent of the slice
  // tables. Inlined BFS (the generic bfsPrune's callback costs too much here).
  const pruneTF = new Uint8Array(N_TWIST * N_FLIP).fill(255);
  {
    const queue = new Int32Array(N_TWIST * N_FLIP);
    let head = 0, tail = 0;
    pruneTF[0] = 0; queue[tail++] = 0;
    while (head < tail) {
      const cur = queue[head++];
      const twist = Math.floor(cur / N_FLIP), flip = cur % N_FLIP;
      const tb = twist * 18, fb = flip * 18;
      const d = pruneTF[cur] + 1;
      for (let m = 0; m < 18; m++) {
        const nx = T.twistMove[tb + m] * N_FLIP + T.flipMove[fb + m];
        if (pruneTF[nx] === 255) { pruneTF[nx] = d; queue[tail++] = nx; }
      }
    }
  }
  const pruneCS = bfsPrune(N_PERM * N_SLICEPERM, 0, (cur, emit) => {
    const cp = Math.floor(cur / N_SLICEPERM), sp = cur % N_SLICEPERM;
    for (let k = 0; k < 10; k++) emit(T.cornerMove[cp * 10 + k] * N_SLICEPERM + T.slicePermMove[sp * 10 + k]);
  });
  const pruneES = bfsPrune(N_PERM * N_SLICEPERM, 0, (cur, emit) => {
    const ep = Math.floor(cur / N_SLICEPERM), sp = cur % N_SLICEPERM;
    for (let k = 0; k < 10; k++) emit(T.edgeMove[ep * 10 + k] * N_SLICEPERM + T.slicePermMove[sp * 10 + k]);
  });
  return { pruneTS, pruneFS, pruneTF, pruneCS, pruneES };
}

// ---------------------------------------------------------------------------
// Search. All budgets are node counters, never the clock.
// ---------------------------------------------------------------------------

const ABORT = { abort: true };
let T = null; // tables
let P = null; // pruning

// A transposition table for phase 2 only. Phase 2's state (corner perm, edge
// perm, slice perm) is the full cube state inside G1, so its verdict at a
// given remaining depth is a property of the state alone: an entry records a
// state whose subtree was searched to that depth without success, and meeting
// it again with no more depth prunes at once. Entries are written only when a
// subtree finishes (a budget abort unwinds past the write), so an entry never
// claims more than was actually searched, and entries stay valid all run.
// (Phase 1 cannot be memoised this way: its coordinates do not determine the
// state phase 2 starts from, so a phase-1 subtree's outcome depends on the
// path taken to reach it, not only on the coordinates.)
const TT_SIZE = 1 << 23;
const tt2Key = new Float64Array(TT_SIZE);
const tt2Depth = new Uint8Array(TT_SIZE);

// Per-depth scratch for child generation (no per-node allocation).
const P1_SCRATCH = [];
for (let d = 0; d <= 16; d++) P1_SCRATCH.push(new Int32Array(18 * 5));
const P2_SCRATCH = [];
for (let d = 0; d <= 24; d++) P2_SCRATCH.push(new Int32Array(10 * 5));

function hPhase1(twist, flip, slice) {
  const a = P.pruneTS[slice * N_TWIST + twist];
  const b = P.pruneFS[slice * N_FLIP + flip];
  const c = P.pruneTF[twist * N_FLIP + flip];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}

// The phase-1 bound, but stops as soon as it exceeds cap (returning cap + 1):
// most children die on the first table, so the other lookups are usually saved.
function hPhase1Cap(twist, flip, slice, cap) {
  const a = P.pruneTS[slice * N_TWIST + twist];
  if (a > cap) return cap + 1;
  const b = P.pruneFS[slice * N_FLIP + flip];
  if (b > cap) return cap + 1;
  const c = P.pruneTF[twist * N_FLIP + flip];
  const m = a > b ? a : b;
  return (m > c ? m : c) > cap ? cap + 1 : (m > c ? m : c);
}

function hPhase2Cap(cp, ep, sp, cap) {
  const a = P.pruneCS[cp * N_SLICEPERM + sp];
  if (a > cap) return cap + 1;
  const b = P.pruneES[ep * N_SLICEPERM + sp];
  return (a > b ? a : b) > cap ? cap + 1 : (a > b ? a : b);
}

function tryTotal(cube, twist0, flip0, slice0, total, budget) {
  const state = { nodes: 0, budget, path1: new Array(16), found: null };
  const h1 = hPhase1(twist0, flip0, slice0);
  const d1min = Math.max(h1, total - 20);
  const d1max = Math.min(13, total);
  for (let d1 = d1min; d1 <= d1max && state.found === null; d1++) {
    try {
      phase1(cube, twist0, flip0, slice0, d1, -1, 0, state, total);
    } catch (e) { if (e !== ABORT) throw e; return { sol: null, nodes: state.nodes }; }
  }
  return { sol: state.found, nodes: state.nodes };
}

const FACE_OF_MOVE = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5];
// SKIP_FACE[lastFace + 1][face]: the usual two-phase move restrictions (never
// the same face twice, and opposite faces only in one fixed order).
const SKIP_FACE = [];
for (let lf = -1; lf < 6; lf++) {
  const row = [false, false, false, false, false, false];
  for (let f = 0; f < 6; f++) {
    if (f === lf) row[f] = true;
    if (lf >= 0 && f === (lf + 3) % 6 && f < lf) row[f] = true;
  }
  SKIP_FACE.push(row);
}

function phase1(origCube, twist, flip, slice, depth, lastFace, len, state, total, hKnown) {
  if (state.found !== null) return;
  if (++state.nodes > state.budget) throw ABORT;
  if ((hKnown === undefined ? hPhase1Cap(twist, flip, slice, depth) : hKnown) > depth) return;
  if (depth === 0) {
    if (twist === 0 && flip === 0 && slice === SLICE_SOLVED) {
      const c = cloneCube(origCube);
      for (let i = 0; i < len; i++) applyInPlace(c, MOVES[state.path1[i]]);
      const cpC = permRank(c.cp);
      const epC = permRank(c.ep.slice(0, 8));
      const spC = permRank(c.ep.slice(8).map((v) => v - 8));
      const limit = total - len;
      const h2 = Math.max(P.pruneCS[cpC * N_SLICEPERM + spC], P.pruneES[epC * N_SLICEPERM + spC]);
      if (h2 <= limit) {
        const path2 = new Array(limit);
        for (let d2 = h2; d2 <= limit; d2++) {
          if (phase2(cpC, epC, spC, d2, -1, 0, path2, state)) {
            state.found = [...state.path1.slice(0, len), ...path2.slice(0, d2).map((k) => P2[k])];
            return;
          }
        }
      }
    }
    return;
  }
  // Generate children into the per-depth scratch, cheapest heuristic first
  // (fixed tie-break: move index), then recurse.
  const scr = P1_SCRATCH[len];
  let n = 0;
  const tb = twist * 18, fb = flip * 18, sb = slice * 18;
  const skip = SKIP_FACE[lastFace + 1];
  const capD = depth - 1;
  for (let m = 0; m < 18; m++) {
    if (skip[FACE_OF_MOVE[m]]) continue;
    // Cheapest tables first: most children die on slice x twist alone, and
    // only survivors pay for the flip and twist x flip lookups. The surviving
    // set and their bounds are exactly hPhase1's, so the search is unchanged.
    const nt = T.twistMove[tb + m];
    const ns = T.sliceMove[sb + m];
    const a = P.pruneTS[ns * N_TWIST + nt];
    if (a > capD) continue;
    const nf = T.flipMove[fb + m];
    const b = P.pruneFS[ns * N_FLIP + nf];
    if (b > capD) continue;
    const c = P.pruneTF[nt * N_FLIP + nf];
    if (c > capD) continue;
    const hh = a > b ? (a > c ? a : c) : (b > c ? b : c);
    const o = n * 5;
    scr[o] = hh; scr[o + 1] = m; scr[o + 2] = nt; scr[o + 3] = nf; scr[o + 4] = ns;
    n++;
  }
  // Insertion sort by (hh, m).
  for (let i = 1; i < n; i++) {
    const o = i * 5;
    const h0 = scr[o], m0 = scr[o + 1], t0 = scr[o + 2], f0 = scr[o + 3], s0 = scr[o + 4];
    let j = i - 1;
    while (j >= 0) {
      const q = j * 5;
      if (scr[q] < h0 || (scr[q] === h0 && scr[q + 1] < m0)) break;
      for (let k = 0; k < 5; k++) scr[q + 5 + k] = scr[q + k];
      j--;
    }
    const o2 = (j + 1) * 5;
    scr[o2] = h0; scr[o2 + 1] = m0; scr[o2 + 2] = t0; scr[o2 + 3] = f0; scr[o2 + 4] = s0;
  }
  for (let i = 0; i < n; i++) {
    const o = i * 5;
    state.path1[len] = scr[o + 1];
    phase1(origCube, scr[o + 2], scr[o + 3], scr[o + 4], depth - 1, FACE_OF_MOVE[scr[o + 1]], len + 1, state, total, scr[o]);
    if (state.found !== null) return;
  }
}

function phase2(cp, ep, sp, depth, lastFace, len, path, state, hKnown) {
  if (++state.nodes > state.budget) throw ABORT;
  const h = hKnown === undefined ? hPhase2Cap(cp, ep, sp, depth) : hKnown;
  if (h > depth) return false;
  if (depth === 0) return cp === 0 && ep === 0 && sp === 0;
  const ck = ((cp * 40320 + ep) * 24 + sp) * 8 + (lastFace + 1);
  const slot = ck % TT_SIZE;
  if (tt2Key[slot] === ck && tt2Depth[slot] >= depth) return false;
  const scr = P2_SCRATCH[len];
  let n = 0;
  const cb = cp * 10, eb = ep * 10, sb = sp * 10;
  for (let k = 0; k < 10; k++) {
    const face = P2_FACE[k];
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === (lastFace + 3) % 6 && face < lastFace) continue;
    const ncp = T.cornerMove[cb + k];
    const nep = T.edgeMove[eb + k];
    const nsp = T.slicePermMove[sb + k];
    const hh = hPhase2Cap(ncp, nep, nsp, depth - 1);
    if (hh <= depth - 1) {
      const o = n * 5;
      scr[o] = hh; scr[o + 1] = k; scr[o + 2] = ncp; scr[o + 3] = nep; scr[o + 4] = nsp;
      n++;
    }
  }
  for (let i = 1; i < n; i++) {
    const o = i * 5;
    const h0 = scr[o], k0 = scr[o + 1], a0 = scr[o + 2], b0 = scr[o + 3], c0 = scr[o + 4];
    let j = i - 1;
    while (j >= 0) {
      const q = j * 5;
      if (scr[q] < h0 || (scr[q] === h0 && scr[q + 1] < k0)) break;
      for (let x = 0; x < 5; x++) scr[q + 5 + x] = scr[q + x];
      j--;
    }
    const o2 = (j + 1) * 5;
    scr[o2] = h0; scr[o2 + 1] = k0; scr[o2 + 2] = a0; scr[o2 + 3] = b0; scr[o2 + 4] = c0;
  }
  for (let i = 0; i < n; i++) {
    const o = i * 5;
    path[len] = scr[o + 1];
    if (phase2(scr[o + 2], scr[o + 3], scr[o + 4], depth - 1, P2_FACE[scr[o + 1]], len + 1, path, state, scr[o])) return true;
  }
  tt2Key[slot] = ck; tt2Depth[slot] = depth;
  return false;
}

// ---------------------------------------------------------------------------
// Driver: six frames, an incumbent pass, then length-target improvement.
// ---------------------------------------------------------------------------

const STAGE1_LADDER = [
  { total: 19, budget: 150000 },
  { total: 20, budget: 200000 },
  { total: 21, budget: 700000 },
  { total: 22, budget: 1000000 },
];
// Stage 2 attacks one length target at a time: a shallow sweep over all six
// frames, then - for the first target only - a deep sweep. A reachable target
// tends to be found in one particular frame (often the inverse), and which one
// is hard to predict, so coverage beats depth until the first hit.
const STAGE2_SHALLOW = 1200000;
const STAGE2_DEEP = 4500000;
const INSTANCE_NODE_CAP = 16000000;
const SET_NODE_BUDGET = 72000000;  // across all instances of the set
const RESERVE_PER_INSTANCE = 800000;

function solveCube(facelets, allowance) {
  let spent = 0;
  const variants = [];
  for (let r = 0; r < 3; r++) {
    const frame = FRAMES[r];
    const c = fromFacelets(conjugateString(facelets, frame));
    variants.push({ cube: c, frame, inv: false, stage1: Infinity });
    variants.push({ cube: invertCube(c), frame, inv: true, stage1: Infinity });
  }
  const mapBack = (v, sol) => {
    let moves = v.inv ? invertMoves(sol) : sol.slice();
    if (v.frame !== FRAMES[0]) moves = moves.map((m) => v.frame.faceMap[Math.floor(m / 3)] * 3 + (m % 3));
    return mergeMoves(moves);
  };
  const attempt = (v, total, slice) => {
    const avail = Math.min(allowance, INSTANCE_NODE_CAP) - spent;
    if (avail <= 0) return null;
    const r = tryTotal(v.cube, twistCoord(v.cube), flipCoord(v.cube), sliceCoord(v.cube), total, Math.min(slice, avail));
    spent += r.nodes;
    return r.sol;
  };

  let best = null;
  // Stage 1: quick incumbent across all frames.
  let tried = 0;
  for (const v of variants) {
    tried++;
    if (best !== null && best.length <= 18) break;
    if (best !== null && best.length <= 19 && tried > 4) break;
    for (const a of STAGE1_LADDER) {
      const sol = attempt(v, a.total, a.budget);
      if (sol !== null) {
        const mapped = mapBack(v, sol);
        v.stage1 = mapped.length;
        if (best === null || mapped.length < best.length) best = mapped;
        break;
      }
    }
  }
  if (best === null) {
    // Fallback: escalating attempts on the identity frame, ignoring the
    // allowance. In practice stage 1 always finds a solution; this keeps
    // the entry total.
    const v = variants[0];
    const ladder = [
      { total: 22, budget: 30000000 }, { total: 24, budget: 80000000 },
      { total: 26, budget: 250000000 }, { total: 28, budget: 800000000 },
    ];
    for (const a of ladder) {
      const r = tryTotal(v.cube, twistCoord(v.cube), flipCoord(v.cube), sliceCoord(v.cube), a.total, a.budget);
      spent += r.nodes;
      if (r.sol !== null) { best = mapBack(v, r.sol); break; }
    }
    if (best === null) throw new Error('no solution found');
    return { moves: best, spent };
  }
  // Stage 2: attack best-1, best-2, ... Frame order: stage-1 length, inverse
  // before normal on ties, then fixed; a frame that scores a hit moves to the
  // front for the next target.
  const order = variants.slice().sort((a, b) => (a.stage1 - b.stage1) || ((b.inv ? 1 : 0) - (a.inv ? 1 : 0)) || (variants.indexOf(a) - variants.indexOf(b)));
  const cap = Math.min(allowance, INSTANCE_NODE_CAP);
  let firstTarget = true;
  for (let target = best.length - 1; target >= 16; target--) {
    let improved = false;
    const passes = firstTarget ? [STAGE2_SHALLOW, STAGE2_DEEP] : [STAGE2_SHALLOW];
    for (const pass of passes) {
      for (const v of order) {
        if (spent >= cap) break;
        const sol = attempt(v, target, pass);
        if (sol !== null) {
          const mapped = mapBack(v, sol);
          if (mapped.length < best.length) {
            best = mapped; improved = true;
            order.splice(order.indexOf(v), 1); order.unshift(v);
          }
          break;
        }
      }
      if (improved) break;
    }
    firstTarget = false;
    if (!improved) break;
  }
  return { moves: best, spent };
}

const moveName = (m) => FACES[Math.floor(m / 3)] + ['', '2', "'"][m % 3];

T = buildMoveTables();
P = buildPruning(T);

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
let bank = SET_NODE_BUDGET;
for (let idx = 0; idx < ids.length; idx++) {
  const id = ids[idx];
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const remainingAfter = ids.length - idx - 1;
  const base = SET_NODE_BUDGET / ids.length;
  const surplus = Math.max(0, bank - base * (remainingAfter + 1));
  const allowance = Math.min(bank - RESERVE_PER_INSTANCE * remainingAfter, base + surplus);
  const { moves, spent } = solveCube(facelets, allowance);
  bank -= spent;
  // Self-check with the cubie model before writing anything.
  const verify = fromFacelets(facelets);
  for (const m of moves) applyInPlace(verify, MOVES[m]);
  if (!isSolvedCube(verify)) throw new Error(`${id}: internal error, solution does not solve`);
  if (DEBUG) console.error(id, 'len', moves.length, 'nodes', spent, 'bank', bank);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
