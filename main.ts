// A two-phase (Kociemba) Rubik's Cube solver, written for this entry.
//
// Phase 1 brings the cube into the subgroup G1 = <U, D, R2, F2, L2, B2> (all corner and
// edge orientations zero, the four middle-layer edges in the middle layer) with an IDA*
// search over the twist / flip / slice coordinates, guided by two BFS pruning tables.
// Phase 2 finishes inside G1 with an IDA* search over the corner-permutation,
// edge-permutation and slice-permutation coordinates, again with BFS pruning tables.
// The driver tries increasing total-length limits (with fixed, deterministic node
// budgets per limit, never the clock), so the first solution returned is a short one;
// a generous final limit guarantees a solution is always found.
//
// The cube's move definition (which cubies each face turn moves) is the competition
// subject's, as published in the kit's generator/subject/cube.mjs (itself cubejs's
// cubie model, MIT). Everything else here - coordinates, tables, search - is this
// entry's own code. Tables are built at startup from the move definition; nothing is
// read from disk besides the instances, and no clock is consulted anywhere.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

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

// The 18 moves (face * 3 + power, power 0/1/2 = quarter / half / counter-quarter),
// each as a cubie, built by composing the quarter turns.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let cur = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  for (let p = 0; p < 3; p++) {
    cur = multiply(cur, BASIC[f]);
    MOVES.push(cur);
  }
}

function multiply(a, b) {
  // a after b's frame: result cubie at position i comes from b's position mapping,
  // matching the subject's cornerMultiply/edgeMultiply (this * m).
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const j = b.cp[i]; cp[i] = a.cp[j]; co[i] = (a.co[j] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = b.ep[i]; ep[i] = a.ep[j]; eo[i] = (a.eo[j] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

function applyInPlace(c, m) {
  const r = multiply(c, m);
  c.cp = r.cp; c.co = r.co; c.ep = r.ep; c.eo = r.eo;
  return c;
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
  const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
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
// Coordinates.
// ---------------------------------------------------------------------------

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) { BINOM.push([]); for (let k = 0; k <= 12; k++) BINOM[n].push(k === 0 ? 1 : n === 0 ? 0 : k > n ? 0 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]); }

function twistCoord(c) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; }
function flipCoord(c) { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + c.eo[i]; return t; }
function sliceCoord(c) {
  // Rank of the set of positions holding the four slice edges (values 8..11).
  let rank = 0, k = 0;
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) { k++; rank += BINOM[i][k]; }
  return rank;
}
const SLICE_SOLVED = 494; // positions {8,9,10,11}: C(8,1)+C(9,2)+C(10,3)+C(11,4)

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
  // Inverse of sliceCoord: the sorted positions of the slice edges.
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

function identityCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}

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
    for (let m = 0; m < 18; m++) twistMove[t * 18 + m] = twistCoord(applyInPlace(structuredCloneCubie(c), MOVES[m]));
  }
  for (let t = 0; t < N_FLIP; t++) {
    const c = identityCube(); let sum = 0;
    for (let i = 0; i < 11; i++) { c.eo[i] = (t >> (10 - i)) & 1; sum += c.eo[i]; }
    c.eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) flipMove[t * 18 + m] = flipCoord(applyInPlace(structuredCloneCubie(c), MOVES[m]));
  }
  for (let t = 0; t < N_SLICE; t++) {
    const pos = slicePositions(t);
    const c = identityCube(); const ep = new Array(12); let si = 0, oi = 0;
    const isPos = new Set(pos);
    for (let i = 0; i < 12; i++) ep[i] = isPos.has(i) ? 8 + si++ : oi++;
    c.ep = ep;
    for (let m = 0; m < 18; m++) sliceMove[t * 18 + m] = sliceCoord(applyInPlace(structuredCloneCubie(c), MOVES[m]));
  }
  for (let r = 0; r < N_PERM; r++) {
    const cp = permUnrank(r, 8, 0);
    const c1 = identityCube(); c1.cp = cp.slice();
    for (let k = 0; k < 10; k++) cornerMove[r * 10 + k] = permRank(applyInPlace(structuredCloneCubie(c1), MOVES[P2[k]]).cp);
    const ep8 = permUnrank(r, 8, 0);
    const c2 = identityCube(); c2.ep = [...ep8, 8, 9, 10, 11];
    for (let k = 0; k < 10; k++) { const after = applyInPlace(structuredCloneCubie(c2), MOVES[P2[k]]); edgeMove[r * 10 + k] = permRank(after.ep.slice(0, 8)); }
  }
  for (let r = 0; r < N_SLICEPERM; r++) {
    const sp = permUnrank(r, 4, 8);
    const c = identityCube(); c.ep = [0, 1, 2, 3, 4, 5, 6, 7, ...sp];
    for (let k = 0; k < 10; k++) { const after = applyInPlace(structuredCloneCubie(c), MOVES[P2[k]]); slicePermMove[r * 10 + k] = permRank(after.ep.slice(8).map((v) => v - 8)); }
  }
  return { twistMove, flipMove, sliceMove, cornerMove, edgeMove, slicePermMove };
}

function structuredCloneCubie(c) { return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() }; }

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
  const pruneCS = bfsPrune(N_PERM * N_SLICEPERM, 0, (cur, emit) => {
    const cp = Math.floor(cur / N_SLICEPERM), sp = cur % N_SLICEPERM;
    for (let k = 0; k < 10; k++) emit(T.cornerMove[cp * 10 + k] * N_SLICEPERM + T.slicePermMove[sp * 10 + k]);
  });
  const pruneES = bfsPrune(N_PERM * N_SLICEPERM, 0, (cur, emit) => {
    const ep = Math.floor(cur / N_SLICEPERM), sp = cur % N_SLICEPERM;
    for (let k = 0; k < 10; k++) emit(T.edgeMove[ep * 10 + k] * N_SLICEPERM + T.slicePermMove[sp * 10 + k]);
  });
  return { pruneTS, pruneFS, pruneCS, pruneES };
}

// ---------------------------------------------------------------------------
// Search. A per-attempt node budget (a plain counter) keeps every run identical.
// ---------------------------------------------------------------------------

const ABORT = { abort: true };
let T = null; // tables
let P = null; // pruning

function solveWithAttempts(cube, attempts) {
  const twist0 = twistCoord(cube), flip0 = flipCoord(cube), slice0 = sliceCoord(cube);
  if (twist0 === 0 && flip0 === 0 && slice0 === SLICE_SOLVED && isSolvedCube(cube)) return [];
  for (const a of attempts) {
    const sol = tryTotal(cube, twist0, flip0, slice0, a.total, a.budget);
    if (sol !== null) return sol;
  }
  return null;
}

// The inverse cube: solving it and inverting the solution solves the original,
// and the two-phase split of the inverse often differs enough to be shorter.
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

// Merge adjacent turns of the same face (powers add mod 4); the phase boundary and
// the inversion above can each leave such a pair, and merging only ever shortens.
function mergeMoves(sol) {
  const stack = [];
  for (const m of sol) {
    const face = Math.floor(m / 3), pow = [1, 2, 3][m % 3];
    const top = stack[stack.length - 1];
    if (top && Math.floor(top / 3) === face) {
      stack.pop();
      const sum = ([1, 2, 3][top % 3] + pow) % 4;
      if (sum !== 0) stack.push(face * 3 + [0, 0, 1, 2][sum]);
    } else stack.push(m);
  }
  return stack;
}

function solve(cube) {
  const attempts = [
    { total: 19, budget: 300000 },
    { total: 20, budget: 3000000 },
    { total: 21, budget: 8000000 },
    { total: 22, budget: 30000000 },
    { total: 23, budget: 80000000 },
    { total: 24, budget: 250000000 },
    { total: 26, budget: 600000000 },
    { total: 28, budget: 1500000000 },
  ];
  let best = solveWithAttempts(cube, attempts);
  if (best === null) throw new Error('no solution found');
  best = mergeMoves(best);
  if (best.length > 19) {
    // One improvement pass on the inverse cube, aiming strictly below best.
    const improve = [];
    for (let t = 19; t < best.length; t++) improve.push({ total: t, budget: t === 19 ? 2500000 : 4000000 });
    const invSol = solveWithAttempts(invertCube(cube), improve);
    if (invSol !== null) {
      const mapped = mergeMoves(invertMoves(invSol));
      if (mapped.length < best.length) return mapped;
    }
  }
  return best;
}

function isSolvedCube(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

function tryTotal(cube, twist0, flip0, slice0, total, budget) {
  const state = { nodes: 0, budget, path1: new Array(13), found: null };
  const h1 = Math.max(P.pruneTS[slice0 * N_TWIST + twist0], P.pruneFS[slice0 * N_FLIP + flip0]);
  const d1min = Math.max(h1, total - 20);
  const d1max = Math.min(12, total);
  for (let d1 = d1min; d1 <= d1max && state.found === null; d1++) {
    try {
      phase1(cube, twist0, flip0, slice0, d1, -1, 0, state, total);
    } catch (e) { if (e !== ABORT) throw e; return null; }
  }
  return state.found;
}

function phase1(origCube, twist, flip, slice, depth, lastFace, len, state, total) {
  if (state.found !== null) return;
  if (++state.nodes > state.budget) throw ABORT;
  const h = Math.max(P.pruneTS[slice * N_TWIST + twist], P.pruneFS[slice * N_FLIP + flip]);
  if (h > depth) return;
  if (depth === 0) {
    if (twist === 0 && flip === 0 && slice === SLICE_SOLVED) {
      // Rebuild the cubie after the phase-1 path and try to finish within total.
      const c = structuredCloneCubie(origCube);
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
  // Generate children, cheapest heuristic first (fixed tie-break: move index).
  const kids = [];
  for (let m = 0; m < 18; m++) {
    const face = Math.floor(m / 3);
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === (lastFace + 3) % 6 && face < lastFace) continue;
    const nt = T.twistMove[twist * 18 + m];
    const nf = T.flipMove[flip * 18 + m];
    const ns = T.sliceMove[slice * 18 + m];
    const hh = Math.max(P.pruneTS[ns * N_TWIST + nt], P.pruneFS[ns * N_FLIP + nf]);
    if (hh <= depth - 1) kids.push([hh, m, nt, nf, ns]);
  }
  kids.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  for (const [, m, nt, nf, ns] of kids) {
    state.path1[len] = m;
    phase1(origCube, nt, nf, ns, depth - 1, Math.floor(m / 3), len + 1, state, total);
    if (state.found !== null) return;
  }
}

function phase2(cp, ep, sp, depth, lastFace, len, path, state) {
  if (++state.nodes > state.budget) throw ABORT;
  const h = Math.max(P.pruneCS[cp * N_SLICEPERM + sp], P.pruneES[ep * N_SLICEPERM + sp]);
  if (h > depth) return false;
  if (depth === 0) return cp === 0 && ep === 0 && sp === 0;
  const kids = [];
  for (let k = 0; k < 10; k++) {
    const face = P2_FACE[k];
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === (lastFace + 3) % 6 && face < lastFace) continue;
    const ncp = T.cornerMove[cp * 10 + k];
    const nep = T.edgeMove[ep * 10 + k];
    const nsp = T.slicePermMove[sp * 10 + k];
    const hh = Math.max(P.pruneCS[ncp * N_SLICEPERM + nsp], P.pruneES[nep * N_SLICEPERM + nsp]);
    if (hh <= depth - 1) kids.push([hh, k, ncp, nep, nsp]);
  }
  kids.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  for (const [, k, ncp, nep, nsp] of kids) {
    path[len] = k;
    if (phase2(ncp, nep, nsp, depth - 1, P2_FACE[k], len + 1, path, state)) return true;
  }
  return false;
}

// ---------------------------------------------------------------------------
// Driver.
// ---------------------------------------------------------------------------

const moveName = (m) => FACES[Math.floor(m / 3)] + ['', '2', "'"][m % 3];

T = buildMoveTables();
P = buildPruning(T);

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  const sol = solve(cube);
  // Self-check with the cubie model before writing anything.
  const verify = structuredCloneCubie(cube);
  for (const m of sol) applyInPlace(verify, MOVES[m]);
  if (!isSolvedCube(verify)) throw new Error(`${id}: internal error, solution does not solve`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol.map(moveName).join(' ') + '\n');
}
