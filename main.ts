// Nonogram solver: exact line solving (placement DP) + probing + depth-first search.
//
// Strategy: propagate each row/column exactly (every placement of its blocks weighed, cells
// all placements agree on are forced) to a fixed point; probe unknown cells both ways at the
// root; then branch depth-first on the first unknown cell of the most constrained line.
// Every decision is driven by counted work (line solves), never by the clock and never by
// unseeded randomness, so two executions write byte-identical answers.
//
// Plain JavaScript in a .ts file: Node 22 strips types natively, and this file uses no
// TypeScript syntax at all, so `node main.ts` runs it as-is.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

export const U = 0; // unknown
export const F = 1; // filled
export const E = 2; // empty

// ---------------------------------------------------------------------------
// Exact line solver.
// solveLine(line, clue, out): `line` holds U/F/E per cell, `clue` the block lengths.
// Returns false when no placement of the blocks fits the known cells; otherwise writes
// into `out` every cell all fitting placements agree on (U where they disagree).
// ---------------------------------------------------------------------------
export function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const fPre = new Int32Array(L + 1);
  const ePre = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    fPre[i + 1] = fPre[i] + (line[i] === F ? 1 : 0);
    ePre[i + 1] = ePre[i] + (line[i] === E ? 1 : 0);
  }
  const noF = (a, b) => fPre[b] - fPre[a] === 0;
  const noE = (a, b) => ePre[b] - ePre[a] === 0;

  // fwd[j * W + i]: the first j blocks fit inside [0, i).
  const W = L + 1;
  const fwd = new Uint8Array((k + 1) * W);
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    for (let i = 1; i <= L; i++) {
      // Cell i-1 stays empty in the prefix.
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== F;
      if (!ok) {
        // Block j-1 ends exactly at i.
        const s = i - len;
        if (s >= 0 && noE(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== F && fwd[(j - 1) * W + s - 1] === 1;
        }
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + L] !== 1) return false;

  // bwd[j * W2 + i]: blocks j..k-1 fit inside [i, L).
  const W2 = L + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    for (let i = L - 1; i >= 0; i--) {
      // Cell i stays empty.
      let ok = line[i] !== F && bwd[base + i + 1] === 1;
      if (!ok) {
        // Block j starts exactly at i.
        const e = i + len;
        if (e <= L && noE(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
        }
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  for (let c = 0; c < L; c++) {
    if (line[c] === F) { out[c] = F; continue; }
    if (line[c] === E) { out[c] = E; continue; }
    // Cell c empty: some split j with the first j blocks before c and the rest after it.
    let canE = false;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE = true; break; }
    }
    // Cell c filled: some block j placed over c.
    let canF = false;
    for (let j = 0; j < k && !canF; j++) {
      const len = clue[j];
      for (let s = c - len + 1; s <= c; s++) {
        if (s < 0 || s + len > L) continue;
        if (!noE(s, s + len)) continue;
        const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[j * W + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1
          ? bwd[k * W2 + e] === 1
          : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
        if (right) { canF = true; break; }
      }
    }
    if (!canE && !canF) return false;
    out[c] = canF && canE ? U : canF ? F : E;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Puzzle helpers.
// ---------------------------------------------------------------------------
export function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function lineClueOf(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === F) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameClue(a, b) {
  return a.length === b.length && a.every((v, i) => v === b[i]);
}

export function gridOk(p, grid) {
  const { width: W, height: H } = p;
  for (let y = 0; y < H; y++) {
    if (!sameClue(lineClueOf(grid.subarray(y * W, (y + 1) * W)), p.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = new Int8Array(H);
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!sameClue(lineClueOf(col), p.cols[x])) return false;
  }
  return true;
}

// Status codes: 1 solved, 0 stuck, -1 contradiction, -2 work budget exhausted.
export const SOLVED = 1;
export const STUCK = 0;
export const CONTRA = -1;
export const BUDGET = -2;

// Line solving to a fixed point on `grid` (changed in place). `ctx` = {work, budget}:
// work counts solveLine calls; the run stops with BUDGET past the budget. `dr`/`dc` are
// the dirty rows/columns to start from (all of them when omitted); only lines a change
// touches are re-solved, so one assignment costs a few line solves, not a whole sweep.
// A line that just became full is solved too: solveLine refuses a full line that does not
// fit its clue, so contradictions surface as soon as a line completes.
export function propagate(p, grid, ctx, dr = null, dc = null) {
  const { width: W, height: H } = p;
  const rowDirty = dr ?? new Uint8Array(H).fill(1);
  const colDirty = dc ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
      if (++ctx.work > ctx.budget) return BUDGET;
      if (!solveLine(rowBuf, p.rows[y], rowOut)) return CONTRA;
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
      if (++ctx.work > ctx.budget) return BUDGET;
      if (!solveLine(colBuf, p.cols[x], colOut)) return CONTRA;
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === U) return STUCK;
  return gridOk(p, grid) ? SOLVED : CONTRA;
}

// Probing: every unknown cell tried both ways with propagation; a value that contradicts
// is ruled out, cells both trials agree on are set. Repeats until a full pass moves nothing.
// Each trial starts from just the tried cell's row and column, so trials stay cheap.
export function probe(p, grid, ctx) {
  const { width: W, height: H } = p;
  let r = propagate(p, grid, ctx);
  if (r !== STUCK) return r;
  const N = grid.length;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < N; cell++) {
      if (grid[cell] !== U) continue;
      if (ctx.work > ctx.budget) return BUDGET;
      const cy = (cell / W) | 0;
      const cx = cell % W;
      const gF = grid.slice();
      gF[cell] = F;
      const drF = new Uint8Array(H);
      const dcF = new Uint8Array(W);
      drF[cy] = 1;
      dcF[cx] = 1;
      const sF = propagate(p, gF, ctx, drF, dcF);
      if (sF === SOLVED) { grid.set(gF); return SOLVED; }
      if (sF === BUDGET) return BUDGET;
      const gE = grid.slice();
      gE[cell] = E;
      const drE = new Uint8Array(H);
      const dcE = new Uint8Array(W);
      drE[cy] = 1;
      dcE[cx] = 1;
      const sE = propagate(p, gE, ctx, drE, dcE);
      if (sE === SOLVED) { grid.set(gE); return SOLVED; }
      if (sE === BUDGET) return BUDGET;
      if (sF === CONTRA && sE === CONTRA) return CONTRA;
      if (sF === CONTRA) { grid.set(gE); moved = true; continue; }
      if (sE === CONTRA) { grid.set(gF); moved = true; continue; }
      let any = false;
      for (let i = 0; i < N; i++) {
        if (grid[i] === U && gF[i] !== U && gF[i] === gE[i]) { grid[i] = gF[i]; any = true; }
      }
      if (any) {
        moved = true;
        r = propagate(p, grid, ctx);
        if (r !== STUCK) return r;
      }
    }
  }
  return STUCK;
}

// The unknown cell to branch on: the first unknown cell of the line with the fewest
// unknown cells (rows scanned first, then columns).
function branchCell(p, grid) {
  const { width: W, height: H } = p;
  let best = -1;
  let bestN = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestN) { bestN = n; best = first; if (n === 1) return best; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestN) { bestN = n; best = first; if (n === 1) return best; }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Simulated annealing for the big, loose puzzles.
//
// Line solving barely moves on the 60-70 tier (a random dense line has almost no forced
// cell), so exact search thrashes there. But any clue-satisfying grid counts, and these
// puzzles have many solutions — so a local search works: keep every row satisfying its
// clue, and drive the sum over columns of "flips needed to satisfy the column clue" to
// zero. Moves slide one block by one cell (2 cells change) or re-place a whole row.
// Deterministic: seeded PRNG, temperature by move count, work counted in lineFlips calls.
// ---------------------------------------------------------------------------

// Seeded PRNG (mulberry32).
export function mulberry32(a) {
  let s = a >>> 0;
  return function () {
    s |= 0;
    s = (s + 0x6d2b79f5) | 0;
    let t = Math.imul(s ^ (s >>> 15), 1 | s);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// Min flips for a fully assigned line (cells of F/E) to satisfy its clue. O(k*L).
export function lineFlips(cells, clue) {
  const L = cells.length;
  const k = clue.length;
  const ePre = new Int32Array(L + 1);
  const fPre = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    ePre[i + 1] = ePre[i] + (cells[i] === F ? 1 : 0);
    fPre[i + 1] = fPre[i] + (cells[i] === E ? 1 : 0);
  }
  // dp[j][i]: min flips for the first j blocks inside [0, i). Two rows only.
  let prev = new Float64Array(L + 1);
  let cur = new Float64Array(L + 1);
  for (let i = 0; i <= L; i++) prev[i] = ePre[i];
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    cur[0] = Infinity;
    for (let i = 1; i <= L; i++) {
      let v = cur[i - 1] + (cells[i - 1] === F ? 1 : 0); // cell i-1 stays empty
      // Block j-1 occupies [s, i): s is forced by the block length (s = i - len).
      const s = i - len;
      if (s >= 0 && (j === 1 || s >= 1)) {
        const val = j === 1
          ? ePre[s]
          : prev[s - 1] + (cells[s - 1] === F ? 1 : 0);
        const cand = val + (fPre[i] - fPre[s]);
        if (cand < v) v = cand;
      }
      cur[i] = v;
    }
    const tmp = prev;
    prev = cur;
    cur = tmp;
  }
  return prev[L];
}

// A random valid placement of `clue` on a line of length L: distribute the slack over
// the k+1 gaps by random weights (not uniform over placements, but always valid).
export function samplePlacement(rng, L, clue) {
  const k = clue.length;
  const sum = clue.reduce((a, b) => a + b, 0);
  const slack = L - sum - (k - 1);
  const gaps = new Array(k + 1).fill(0);
  const w = [];
  let tot = 0;
  for (let i = 0; i <= k; i++) {
    const x = rng() + 0.05;
    w.push(x);
    tot += x;
  }
  let assigned = 0;
  for (let i = 0; i <= k; i++) {
    const v = i === k ? slack - assigned : Math.floor((w[i] / tot) * slack);
    gaps[i] = v;
    assigned += v;
  }
  const line = new Int8Array(L).fill(E);
  let pos = gaps[0];
  for (let j = 0; j < k; j++) {
    for (let t = 0; t < clue[j]; t++) line[pos + t] = F;
    pos += clue[j] + (j < k - 1 ? 1 + gaps[j + 1] : gaps[k]);
  }
  return line;
}

// The blocks of a fully assigned row: [[start, len], ...].
function rowBlocks(row, W) {
  const out = [];
  let x = 0;
  while (x < W) {
    if (row[x] === F) {
      const s = x;
      while (x < W && row[x] === F) x++;
      out.push([s, x - s]);
    } else x++;
  }
  return out;
}

// Simulated annealing on `grid` (changed in place). `rng` seeded by the caller.
// Returns SOLVED when the energy reaches zero, STUCK when stalled out, BUDGET when the
// work budget runs out. `ctx.work` counts lineFlips calls.
export function saSolve(p, grid, ctx, rng) {
  const { width: W, height: H } = p;
  // Random valid placement per row.
  for (let y = 0; y < H; y++) {
    const pl = samplePlacement(rng, W, p.rows[y]);
    for (let x = 0; x < W; x++) grid[y * W + x] = pl[x];
  }
  const colBuf = new Int8Array(H);
  const colE = new Float64Array(W);
  let energy = 0;
  const colFlips = (x) => {
    for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
    ctx.work++;
    return lineFlips(colBuf, p.cols[x]);
  };
  for (let x = 0; x < W; x++) {
    colE[x] = colFlips(x);
    energy += colE[x];
    if (ctx.work > ctx.budget) return BUDGET;
  }
  if (energy === 0) return gridOk(p, grid) ? SOLVED : STUCK;

  const rowBuf = new Int8Array(W);
  const maxMoves = 2000000;
  let moves = 0;
  let best = energy;
  let bestGrid = grid.slice();
  let stall = 0;
  const T0 = 2.0;
  while (ctx.work <= ctx.budget && energy > 0 && moves < maxMoves) {
    moves++;
    // Temperature falls linearly with moves (work-based, never the clock).
    const T = T0 * (1 - moves / maxMoves) + 0.05;
    const y = Math.floor(rng() * H);
    const rowBase = y * W;
    for (let x = 0; x < W; x++) rowBuf[x] = grid[rowBase + x];
    let changed = null; // [x, oldVal, newVal][]
    if (rng() < 0.08) {
      // Whole-row re-placement (the big jump).
      const pl = samplePlacement(rng, W, p.rows[y]);
      changed = [];
      for (let x = 0; x < W; x++) {
        if (pl[x] !== rowBuf[x]) changed.push([x, rowBuf[x], pl[x]]);
      }
      if (changed.length === 0) continue;
    } else {
      // Slide one block by one cell.
      const blocks = rowBlocks(rowBuf, W);
      if (blocks.length === 0) continue;
      const bi = Math.floor(rng() * blocks.length);
      const [s, len] = blocks[bi];
      const lo = bi === 0 ? 0 : blocks[bi - 1][0] + blocks[bi - 1][1] + 1;
      const hi = bi === blocks.length - 1 ? W - len : blocks[bi + 1][0] - 1 - len;
      const dir = rng() < 0.5 ? -1 : 1;
      if (dir < 0 && s > lo) {
        changed = [[s - 1, E, F], [s + len - 1, F, E]];
      } else if (dir > 0 && s < hi) {
        changed = [[s, F, E], [s + len, E, F]];
      } else continue;
    }
    // Delta energy over the columns the move touches.
    let dE = 0;
    const touched = [];
    for (const [x] of changed) {
      for (let y2 = 0; y2 < H; y2++) colBuf[y2] = grid[y2 * W + x];
      // Apply the move to the column buffer for the new value.
      for (const [cx, , nv] of changed) if (cx === x) colBuf[y] = nv;
      ctx.work++;
      const ne = lineFlips(colBuf, p.cols[x]);
      dE += ne - colE[x];
      touched.push([x, ne]);
    }
    const accept = dE <= 0 || rng() < Math.exp(-dE / T);
    if (accept) {
      for (const [x, , nv] of changed) grid[rowBase + x] = nv;
      for (const [x, ne] of touched) colE[x] = ne;
      energy += dE;
      if (energy < best) {
        best = energy;
        bestGrid = grid.slice();
        stall = 0;
      } else stall++;
      if (energy === 0) return gridOk(p, grid) ? SOLVED : STUCK;
    } else stall++;
    if (stall > 120000) {
      // Restart from the best grid seen, reheated by resetting the move counter.
      grid.set(bestGrid);
      for (let x = 0; x < W; x++) colE[x] = colFlips(x);
      energy = best;
      stall = 0;
      moves = 0;
      if (ctx.work > ctx.budget) return BUDGET;
    }
  }
  if (energy === 0) return gridOk(p, grid) ? SOLVED : STUCK;
  grid.set(bestGrid);
  return STUCK;
}

// Depth-first search: probe at the root, propagate at deeper nodes, branch filled first
// (the planted grids run dense, so filled is the likelier value). Each branch starts
// propagation from just the branched cell's row and column. Returns the solved grid
// or null when the tree is exhausted or the work budget runs out.
export function search(p, grid, ctx) {
  const { width: W, height: H } = p;
  const visit = (g, depth, dr, dc) => {
    const s = depth === 0 ? probe(p, g, ctx) : propagate(p, g, ctx, dr, dc);
    if (s === SOLVED) return g;
    if (s !== STUCK) return null;
    const cell = branchCell(p, g);
    if (cell < 0) return null;
    for (const v of [F, E]) {
      const g2 = g.slice();
      g2[cell] = v;
      const dr2 = new Uint8Array(H);
      const dc2 = new Uint8Array(W);
      dr2[(cell / W) | 0] = 1;
      dc2[cell % W] = 1;
      const r = visit(g2, depth + 1, dr2, dc2);
      if (r) return r;
      if (ctx.work > ctx.budget) return null;
    }
    return null;
  };
  return visit(grid, 0, null, null);
}

// Coordinate-descent solver. Every row always satisfies its clue; energy is the sum
// over columns of min-flips to satisfy the column clue. One row update replaces the
// row with the placement that minimises total energy EXACTLY: for each column the
// cost of the cell being filled vs empty is its min-flips with that cell forced
// (one lineFlips call per column), then a small DP over the row picks the cheapest
// valid placement. Energy therefore never rises inside a sweep. Local minima are
// escaped with random kicks (re-place a few rows) and fresh restarts. Deterministic:
// the only randomness is the seeded rng (row order, kicks, restarts).
export function cdSolve(p, grid, ctx, rng, onEvent) {
  const W = p.width, H = p.height;
  const log = onEvent || (() => {});
  const colBuf = new Int8Array(H);
  const colE = new Int32Array(W);
  const cF = new Int32Array(W);
  const cE = new Int32Array(W);
  const place = new Int8Array(W);
  const order = new Int32Array(H);
  for (let y = 0; y < H; y++) order[y] = y;

  const recomputeColE = () => {
    let total = 0;
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
      colE[x] = lineFlips(colBuf, p.cols[x]);
      ctx.work++;
      total += colE[x];
    }
    return total;
  };
  const randomiseRows = (rows) => {
    for (const y of rows) {
      const pl = samplePlacement(rng, W, p.rows[y]);
      for (let x = 0; x < W; x++) grid[y * W + x] = pl[x];
    }
  };
  // Replace row y with its energy-minimal placement. Returns the energy delta (<= 0).
  const rowUpdate = (y) => {
    const clue = p.rows[y];
    const k = clue.length;
    for (let x = 0; x < W; x++) {
      const cur = grid[y * W + x];
      for (let yy = 0; yy < H; yy++) colBuf[yy] = grid[yy * W + x];
      colBuf[y] = 1 - cur;
      const flipped = lineFlips(colBuf, p.cols[x]);
      ctx.work++;
      if (cur === F) { cF[x] = colE[x]; cE[x] = flipped; }
      else { cE[x] = colE[x]; cF[x] = flipped; }
    }
    // DP over the row with per-cell costs cF/cE. dp[j][i]: min cost, first j blocks in [0,i).
    const preF = new Int32Array(W + 1);
    const preE = new Int32Array(W + 1);
    for (let i = 0; i < W; i++) { preF[i + 1] = preF[i] + cF[i]; preE[i + 1] = preE[i] + cE[i]; }
    const INF = 1e9;
    const dp = new Int32Array((k + 1) * (W + 1)).fill(INF);
    for (let i = 0; i <= W; i++) dp[i] = preE[i];
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      for (let i = 1; i <= W; i++) {
        let v = dp[j * (W + 1) + i - 1] < INF ? dp[j * (W + 1) + i - 1] + cE[i - 1] : INF;
        const s = i - len;
        if (s >= 0 && (j === 1 || s >= 1)) {
          const pre = j === 1 ? preE[s] : dp[(j - 1) * (W + 1) + s - 1] + cE[s - 1];
          const cand = pre + (preF[i] - preF[s]);
          if (cand < v) v = cand;
        }
        dp[j * (W + 1) + i] = v;
      }
    }
    // Traceback: prefer the empty transition on ties.
    place.fill(E);
    let j = k, i = W;
    while (j > 0 && i > 0) {
      const here = dp[j * (W + 1) + i];
      const left = dp[j * (W + 1) + i - 1];
      if (left < INF && here === left + cE[i - 1]) { place[i - 1] = E; i--; continue; }
      const s = i - clue[j - 1];
      if (s < 0) break; // cannot happen on a feasible row; guard only
      for (let t = s; t < i; t++) place[t] = F;
      i = j === 1 ? s : s - 1;
      j--;
    }
    let delta = 0;
    for (let x = 0; x < W; x++) {
      const nv = place[x];
      if (nv !== grid[y * W + x]) {
        grid[y * W + x] = nv;
        delta += (nv === F ? cF[x] : cE[x]) - colE[x];
        colE[x] = nv === F ? cF[x] : cE[x];
      }
    }
    return delta;
  };

  const allRows = new Int32Array(H);
  for (let y = 0; y < H; y++) allRows[y] = y;
  randomiseRows(allRows);
  let energy = recomputeColE();
  if (energy === 0) return gridOk(p, grid) ? SOLVED : UNSOLVED;
  const bestGrid = new Int8Array(grid);
  let best = energy;
  let kicks = 0;
  while (ctx.work <= ctx.budget) {
    // Sweeps to a local minimum.
    let changed = true;
    while (changed && ctx.work <= ctx.budget) {
      changed = false;
      // Shuffle row order (seeded).
      for (let i = H - 1; i > 0; i--) {
        const j2 = Math.floor(rng() * (i + 1));
        const t = order[i]; order[i] = order[j2]; order[j2] = t;
      }
      for (let oi = 0; oi < H; oi++) {
        const d = rowUpdate(order[oi]);
        if (d < 0) {
          energy += d;
          changed = true;
          if (energy === 0) return gridOk(p, grid) ? SOLVED : UNSOLVED;
        }
        if (ctx.work > ctx.budget) break;
      }
    }
    if (energy === 0) return gridOk(p, grid) ? SOLVED : UNSOLVED;
    if (energy < best) { best = energy; bestGrid.set(grid); }
    log('local-min', energy, ctx.work);
    if (ctx.work > ctx.budget) break;
    // Escape: a few kicks, then a fresh restart.
    if (kicks < 3) {
      const kickRows = new Set();
      while (kickRows.size < Math.min(6, H)) kickRows.add(Math.floor(rng() * H));
      randomiseRows([...kickRows]);
      kicks++;
    } else {
      randomiseRows(allRows);
      kicks = 0;
    }
    energy = recomputeColE();
    if (energy === 0) return gridOk(p, grid) ? SOLVED : UNSOLVED;
    if (energy < best) { best = energy; bestGrid.set(grid); }
  }
  grid.set(bestGrid);
  return BUDGET;
}

// Work budget for one puzzle, in solveLine calls, by its size. The wall is 60 s for the
// whole set of 10; these caps keep the slowest set far inside it (calibrated on the
// practice set and fresh drawn sets — see SUBMISSION.md).
function puzzleBudget(p) {
  const cells = p.width * p.height;
  if (cells <= 900) return 60000;
  if (cells <= 2500) return 150000;
  return 250000;
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === F ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const puzzles = ids.map((id) => ({
    id,
    ...parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
  }));
  // Smaller puzzles first: they settle fast and leave the work budget for the big ones.
  const order = puzzles.slice().sort((a, b) => a.width * a.height - b.width * b.height);
  const GLOBAL_BUDGET = 900000;
  let globalWork = 0;
  const solved = new Map();
  for (const pz of order) {
    const cells = pz.width * pz.height;
    const grid = new Int8Array(cells);
    const budget = Math.min(puzzleBudget(pz), GLOBAL_BUDGET - globalWork);
    const ctx = { work: 0, budget: Math.max(budget, 0) };
    // Small/medium puzzles: exact search first (it settles them), coordinate descent as fallback.
    // Big loose puzzles: coordinate descent first (exact search thrashes there),
    // annealing as fallback on the remaining budget.
    const rng = mulberry32(0x9e3779b9 ^ (pz.width * 1000 + pz.height));
    let r = null;
    if (budget > 0) {
      if (cells <= 2500) {
        r = search(pz, grid, ctx);
        if (!r && ctx.work < ctx.budget) r = cdSolve(pz, grid, ctx, rng) === SOLVED ? grid : null;
      } else {
        r = cdSolve(pz, grid, ctx, rng) === SOLVED ? grid : null;
        if (!r && ctx.work < ctx.budget) r = saSolve(pz, grid, ctx, rng) === SOLVED ? grid : null;
      }
    }
    globalWork += ctx.work;
    solved.set(pz.id, r ?? grid);
  }
  for (const pz of puzzles) {
    mkdirSync(join(O, pz.id), { recursive: true });
    writeFileSync(join(O, pz.id, 'solution.txt'), gridText(pz, solved.get(pz.id)));
  }
}

if (process.argv[1] && process.argv[1].endsWith('main.ts')) main();
