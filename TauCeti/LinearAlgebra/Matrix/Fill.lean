/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Tree
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.LinearAlgebra.Matrix.GaussianElimination
public import TauCeti.LinearAlgebra.Matrix.SparsityGraph
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv
import TauCeti.LinearAlgebra.Matrix.PosDef.Sylvester

/-!
# Fill of LU and Cholesky factorizations

Gaussian elimination on a matrix `A` can create nonzero entries where `A` has zeros, the *fill*.
Symmetric elimination is modelled by elimination on the graph `Matrix.matrixGraph A`: stage `k`
of elimination creates a nonzero entry `(i, j)` only where the elimination of the vertex `k`
creates an edge `{i, j}`. Hence every nonzero entry off the diagonal of the factors of an LU
factorization over an integral domain whose proper leading principal minors are nonzero, and of
the Cholesky factor of a positive definite matrix, is an edge of the filled graph
`SimpleGraph.filledGraph (Matrix.matrixGraph A)`. No pivot condition is needed for the
reduced matrices: a stage with a zero pivot changes nothing.

The inclusion is not an equality for every matrix, since terms may cancel: the matrix
`[[1, 1, 1], [1, 2, 1], [1, 1, 2]]` has a complete filled graph while its LU factor has
`L 2 1 = 0`. Equality holds when the off-diagonal nonzero pattern is symmetric, the
off-diagonal entries are nonpositive and the pivots are positive. For example, in `I + L(G)`
with `L(G)` the Laplacian of a graph `G`, elimination creates entries by adding terms of one sign.
Hence every graph is the graph of a positive
definite matrix whose Cholesky factor has a nonzero below the diagonal exactly at the edges of
the filled graph.

## Main results

* `Matrix.eliminationGraph_adj_of_gaussReduced_ne_zero`: a nonzero entry `(i, j)`, `i ≠ j`, of
  the matrix after `k` stages of elimination, in the rows and columns not yet eliminated, is an
  edge of the `k`-th elimination graph of `matrixGraph A`.
* `Matrix.IsLU.adj_filledGraph`: **LU fill lies in the filled graph.** Over an integral domain,
  if the proper leading principal minors of `A` are nonzero and `A = L * U` is an LU
  factorization, then a nonzero `L i j` or `U j i` with `j < i` is an edge of the filled graph of
  `matrixGraph A`.
* `Matrix.PosDef.matrixGraph_le_iff_of_eq_conjTranspose_mul_diagonal_mul`: **no fill for a perfect
  elimination ordering.** If the natural order is a perfect elimination ordering of `G` and
  `M = Wᴴ * diagonal d * W` is positive definite with `W` upper unitriangular, then `M` vanishes
  off the edges of `G` exactly when `W` does.
* `TauCeti.cholesky_ne_zero_adj_filledGraph`: **Cholesky fill.** A nonzero entry below the
  diagonal of the Cholesky factor of a positive definite real matrix is an edge of the filled
  graph.
* `TauCeti.cholesky_eq_zero_of_isVertexSetSeparator`: **separation forces a zero.** If a
  positive definite `A` vanishes off the edges of `G` and the indices `k > i` other than `j`
  separate `i` from `j` in `G`, then the Cholesky factor of `A` vanishes at `(j, i)`.
* `TauCeti.cholesky_eq_zero_of_bandwidth`: **the Cholesky factor keeps the bandwidth** of a
  positive definite matrix.
* `Matrix.gaussReduced_apply_ne_zero_iff`: if the off-diagonal entries are nonpositive and
  nonzero exactly at the edges of a graph `G`, and the pivots are positive, then after `k` stages
  the off-diagonal entries in rows not yet eliminated (`k ≤ i`) are nonzero exactly at the edges
  of the `k`-th elimination graph of `G`.
* `TauCeti.cholesky_ne_zero_iff_adj_filledGraph`: for a positive definite real matrix with
  nonpositive off-diagonal entries, the Cholesky pattern below the diagonal is the filled graph.
* `TauCeti.exists_posDefMatrix_cholesky_pattern`: **the filled graph is attained** by the
  Cholesky pattern of a positive-definite matrix with the given graph.
* `TauCeti.cholesky_eq_reindex_iff`: relabelling the rows and columns of a positive definite
  matrix by a permutation `σ` relabels its Cholesky factor exactly when `σ` keeps the order of
  the indices of every nonzero entry of the factor below the diagonal.
* `TauCeti.cholesky_eq_reindex_of_isTopological`: **equivalent reorderings, matrix form.** If `σ`
  numbers every vertex of the elimination tree of `matrixGraph A` before its parent, the
  Cholesky factor of the relabelled matrix is the relabelled Cholesky factor of `A`.
* `TauCeti.card_cholesky_ne_zero_of_isTopological`: such a reordering keeps the number of
  nonzero entries of the Cholesky factor.

For the Cholesky factor `L` of the precision matrix `Q` of a Gaussian vector, the zeros of `L`
are conditional independences (`TauCeti.Probability.cholesky_eq_zero_iff_condIndepFun`); the
separation and bandwidth results find zeros of `L` from the graph of `Q` alone, without computing
`L`.

Renumbering the unknowns usually changes the fill. A renumbering that is a topological ordering
of the elimination tree, such as a postordering, does not: by Liu's theorem it keeps the order of
the endpoints of every edge of the filled graph, hence of the indices of every nonzero entry of
the Cholesky factor, so the relabelled factor is still lower triangular and, by uniqueness, it is
the Cholesky factor of the relabelled matrix. The graph-level form of this statement is
`SimpleGraph.filledGraph_map_of_isTopological`.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, (4.12.2),
  p. 276.
* T. A. Davis, S. Rajamanickam and W. M. Sid-Lakhdar, *A survey of direct methods for sparse
  linear systems*, Acta Numerica 25 (2016), 383–566, Section 4, p. 395, and Section 4.1,
  p. 398.
* D. J. Rose, *Triangulated graphs and the elimination process*, J. Math. Anal. Appl. 32 (1970),
  597–609.
* J. W. H. Liu, *The role of elimination trees in sparse factorization*, SIAM J. Matrix Anal.
  Appl. 11 (1990), 134–172.
* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Corollary 2.2, p. 42, and Theorem 2.9, p. 45.
-/

public section

open SimpleGraph

namespace Matrix

variable {K : Type*} {n : ℕ}

/-- **Fill of a stage of elimination.** If after `k` stages of Gaussian elimination without
pivoting the entry `(i, j)`, `i ≠ j`, with `k ≤ i` and `k ≤ j`, is nonzero, then `{i, j}` is an
edge of the `k`-th elimination graph of `matrixGraph A`. No pivot is assumed nonzero. -/
theorem eliminationGraph_adj_of_gaussReduced_ne_zero [DivisionRing K]
    (A : Matrix (Fin n) (Fin n) K) {k : ℕ} {i j : Fin n} (hij : i ≠ j) (hi : k ≤ i) (hj : k ≤ j)
    (h : gaussReduced A k i j ≠ 0) : ((matrixGraph A).eliminationGraph k).Adj i j := by
  induction k generalizing i j with
  | zero =>
    rw [eliminationGraph_zero]
    exact matrixGraph_adj.2 ⟨hij, Or.inl (by rwa [gaussReduced_zero] at h)⟩
  | succ k ih =>
    have hk : k < n := by have := i.isLt; omega
    set v : Fin n := ⟨k, hk⟩
    have hvi : v < i := Fin.lt_def.2 (by simp only [v]; omega)
    have hvj : v ≠ j := fun hv ↦ by simp only [← hv, v] at hj; omega
    -- the entry after stage `k` is `a i j - a i k / a k k * a k j` with `a` the matrix before it
    rw [gaussReduced_succ A hk, gaussStep_apply_of_lt_of_le _ hvi
      (Fin.le_def.2 (by simp only [v]; omega))] at h
    rw [eliminationGraph_succ_of_lt _ hk, eliminateVertex_adj]
    refine ⟨hij, hvi.ne', hvj.symm, ?_⟩
    by_cases h₀ : gaussReduced A k i j = 0
    · rw [h₀, zero_sub, neg_ne_zero] at h
      exact Or.inr ⟨ih hvi.ne' (by omega) le_rfl (div_ne_zero_iff.1 (left_ne_zero_of_mul h)).1,
        ih hvj le_rfl (by omega) (right_ne_zero_of_mul h)⟩
    · exact Or.inl (ih hij (by omega) (by omega) h₀)

/-- LU fill over a field, through Gaussian elimination: `L` and `U` are the multipliers and the
result of elimination without pivoting. -/
private theorem IsLU.adj_filledGraph_of_field [Field K] {A L U : Matrix (Fin n) (Fin n) K}
    (h : IsLU A L U) (hA : ∀ k (hk : k < n), (A.leadingBlock k hk.le).det ≠ 0) {i j : Fin n}
    (hji : j < i) (hLU : L i j ≠ 0 ∨ U j i ≠ 0) : (matrixGraph A).filledGraph.Adj i j := by
  obtain ⟨rfl, rfl⟩ :=
    (isLU_gaussLower_gaussReduced A ((gaussPivot_ne_zero_iff A).2 hA)).unique h hA
  refine eliminationGraph_le_filledGraph _ j ?_
  rcases hLU with hL | hU
  · rw [gaussLower_apply_of_lt A hji] at hL
    exact eliminationGraph_adj_of_gaussReduced_ne_zero A hji.ne' (Fin.le_def.1 hji.le) le_rfl
      (div_ne_zero_iff.1 hL).1
  · rw [gaussReduced_apply_of_le A j.isLt.le] at hU
    exact (eliminationGraph_adj_of_gaussReduced_ne_zero A hji.ne le_rfl
      (Fin.le_def.1 hji.le) hU).symm

/-- **LU fill lies in the filled graph.** Over an integral domain, if the proper leading principal
minors of `A` are nonzero and `A = L * U` is an LU factorization, then a nonzero `L i j` or
`U j i` with `j < i` is an edge of the filled graph of `matrixGraph A`. -/
theorem IsLU.adj_filledGraph [CommRing K] [IsDomain K] {A L U : Matrix (Fin n) (Fin n) K}
    (h : IsLU A L U) (hA : ∀ k (hk : k < n), (A.leadingBlock k hk.le).det ≠ 0) {i j : Fin n}
    (hji : j < i) (hLU : L i j ≠ 0 ∨ U j i ≠ 0) : (matrixGraph A).filledGraph.Adj i j := by
  -- pass to the field of fractions, where the factorization comes from elimination
  let f := algebraMap K (FractionRing K)
  have hf : Function.Injective f := IsFractionRing.injective K (FractionRing K)
  rw [← matrixGraph_map hf]
  refine (h.map f).adj_filledGraph_of_field (fun k hk ↦ ?_) hji ?_
  · rw [leadingBlock_eq_submatrix, ← f.map_det_submatrix, ← leadingBlock_eq_submatrix]
    exact (map_ne_zero_iff f hf).2 (hA k hk)
  · simpa only [map_apply, map_ne_zero_iff f hf] using hLU

/-- **No cancellation under nonpositive off-diagonal entries: support.** Let the entries of `A`
off the diagonal be nonpositive, nonzero exactly at the edges of a graph `G`, and let the pivots of
the first `k` stages of elimination be positive. Then after `k` stages, an entry `(i, j)`, `i ≠ j`,
in the rows not yet eliminated (`k ≤ i`) is nonzero exactly when `{i, j}` is an edge of the `k`-th
elimination graph of `G`. -/
theorem gaussReduced_apply_ne_zero_iff [DivisionRing K] [PartialOrder K] [IsStrictOrderedRing K]
    [MulPosReflectLT K]
    {A : Matrix (Fin n) (Fin n) K} {G : SimpleGraph (Fin n)} (hA : ∀ i j, i ≠ j → A i j ≤ 0)
    (hG : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)) {k : ℕ}
    (hp : ∀ v : Fin n, (v : ℕ) < k → 0 < gaussPivot A v) {i j : Fin n} (hij : i ≠ j)
    (hi : k ≤ i) : gaussReduced A k i j ≠ 0 ↔ (G.eliminationGraph k).Adj i j := by
  induction k generalizing i j with
  | zero =>
    rw [gaussReduced_zero, eliminationGraph_zero]
    exact hG i j hij
  | succ k ih =>
    have hk : k < n := by have := i.isLt; omega
    have hp' (w : Fin n) (hw : (w : ℕ) < k) : 0 < gaussPivot A w := hp w (by omega)
    rcases Nat.lt_or_ge (j : ℕ) (k + 1) with hj | hj
    · -- the column `j` is cleared below the diagonal, and `j` is isolated after its elimination
      rw [gaussReduced_apply_eq_zero A (Fin.lt_def.2 (by omega)) hj (hp j hj).ne']
      exact iff_of_false (not_not.2 rfl)
        fun h ↦ (le_of_eliminationGraph_adj h.symm).not_gt hj
    set v : Fin n := ⟨k, hk⟩
    have hvi : v < i := Fin.lt_def.2 (by simp only [v]; omega)
    have hvj : v < j := Fin.lt_def.2 (by simp only [v]; omega)
    have hp₀ (w : Fin n) (hw : (w : ℕ) < k) := (hp' w hw).le
    have hij₀ := gaussReduced_apply_nonpos hA hp₀ hij
    have hij₁ := ih hp' hij (by omega)
    have hiv₀ := gaussReduced_apply_nonpos hA hp₀ hvi.ne'
    have hiv₁ := ih hp' hvi.ne' (by omega)
    have hvj₀ := gaussReduced_apply_nonpos hA hp₀ hvj.ne
    have hvj₁ := ih hp' hvj.ne le_rfl
    have hpv : 0 < gaussReduced A k v v := by
      simpa only [gaussPivot_def, v] using hp v (by simp only [v]; omega)
    rw [gaussReduced_succ A hk, gaussStep_apply_of_lt_of_le _ hvi hvj.le,
      eliminationGraph_succ_of_lt _ hk, eliminateVertex_adj, ← hij₁, ← hiv₁, ← hvj₁]
    -- the subtracted term is a product of two nonpositive entries divided by a positive pivot
    have ht : 0 ≤ gaussReduced A k i v / gaussReduced A k v v * gaussReduced A k v j :=
      mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hiv₀ hpv.le) hvj₀
    -- an entry `≤ 0` equals a term `≥ 0` only when both vanish
    have hat {a t : K} (ha : a ≤ 0) (ht : 0 ≤ t) : a = t ↔ a = 0 ∧ t = 0 :=
      ⟨fun h ↦ ⟨le_antisymm ha (h ▸ ht), le_antisymm (h ▸ ha) ht⟩, fun h ↦ h.1.trans h.2.symm⟩
    simp only [ne_eq, sub_eq_zero, hat hij₀ ht, mul_eq_zero, div_eq_zero_iff, hpv.ne', or_false,
      hij, not_false_eq_true, true_and]
    exact ⟨fun h ↦ ⟨hvi.ne', hvj.ne', by tauto⟩, fun h ↦ by tauto⟩

/-- **A perfect elimination ordering has no fill.** Let the natural order of `Fin n` be a perfect
elimination ordering of `G`, and let `M = Wᴴ * diagonal d * W` be positive definite with `W` upper
unitriangular. Then `M` vanishes off the edges of `G` exactly when `W` does. -/
theorem PosDef.matrixGraph_le_iff_of_eq_conjTranspose_mul_diagonal_mul [Field K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] {M W : Matrix (Fin n) (Fin n) K} {d : Fin n → K}
    {G : SimpleGraph (Fin n)} (hG : G.IsPerfectEliminationOrder (Equiv.refl (Fin n)))
    (hM : M.PosDef) (hW : W.IsUpperUnitriangular) (h : M = Wᴴ * diagonal d * W) :
    matrixGraph M ≤ G ↔ matrixGraph W ≤ G := by
  have hle {k l : Fin n} (hl : W k l ≠ 0) : k ≤ l :=
    le_of_not_gt fun hlt ↦ hl (hW.isUpperTriangular hlt)
  refine ⟨fun hMG i j hij ↦ ?_, fun hWG ↦ matrixGraph_le_iff.2 fun i j hij hadj ↦ ?_⟩
  · -- `M = Wᴴ * (diagonal d * W)` is the LU factorization, so `W` lies in the filled graph
    have hLU : IsLU M Wᴴ (diagonal d * W) :=
      ⟨hW.isUpperTriangular.conjTranspose, fun i ↦ by simp [hW.apply_diag],
        (blockTriangular_diagonal d).mul hW.isUpperTriangular, by rw [h, Matrix.mul_assoc]⟩
    have hfill {k l : Fin n} (hkl : k ≠ l) (hne : W k l ≠ 0) : G.Adj k l :=
      (filledGraph_le_of_isPerfectEliminationOrder hMG hG (hLU.adj_filledGraph
        (fun m hm ↦ ((posDef_iff_forall_det_leadingMinor_pos hM.isHermitian).1 hM m hm.le).ne')
        ((hle hne).lt_of_ne hkl) (Or.inl (by simpa using hne)))).symm
    obtain ⟨hne, hij | hji⟩ := matrixGraph_adj.1 hij
    exacts [hfill hne hij, (hfill hne.symm hji).symm]
  · -- a nonzero term `star (W k i) * d k * W k j` makes `i` and `j` neighbours of `k` after `k`
    rw [h, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [mul_diagonal, conjTranspose_apply]
    by_contra hne
    have hki : W k i ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hkj : W k j ≠ 0 := right_ne_zero_of_mul hne
    have hG' {l : Fin n} (hkl : k ≠ l) (hl : W k l ≠ 0) : G.Adj k l :=
      hWG (matrixGraph_adj.2 ⟨hkl, Or.inl hl⟩)
    rcases eq_or_ne k i with rfl | hi
    · exact hadj (hG' hij hkj)
    rcases eq_or_ne k j with rfl | hj
    · exact hadj (hG' hi hki).symm
    exact hadj (hG.adj (hG' hi hki) (hG' hj hkj) ((hle hki).lt_of_ne hi) ((hle hkj).lt_of_ne hj)
      hij)

end Matrix

namespace TauCeti

/-- **Cholesky fill.** A nonzero entry `(i, j)`, `j < i`, of the Cholesky factor of a positive
definite real matrix `A` is an edge of the filled graph of `matrixGraph A`. -/
theorem cholesky_ne_zero_adj_filledGraph {n : ℕ} (A : PosDefMatrix n) {i j : Fin n} (hji : j < i)
    (h : (cholesky A).val i j ≠ 0) :
    (Matrix.matrixGraph (A.val : Matrix (Fin n) (Fin n) ℝ)).filledGraph.Adj i j := by
  -- the Cholesky factor is the `LDLᴴ` factor `L` with its columns scaled
  rw [cholesky_coe, Matrix.mul_diagonal] at h
  have hA := A.property
  exact hA.isLU_ldl.adj_filledGraph
    (fun k hk ↦ ((Matrix.posDef_iff_forall_det_leadingMinor_pos hA.isHermitian).1 hA k hk.le).ne')
    hji (Or.inl (left_ne_zero_of_mul h))

/-- **Separation forces a zero of the Cholesky factor** (Rue–Held, Corollary 2.2). Let `A` be a
positive definite real matrix that vanishes off the edges of a graph `G`. If the indices `k` with
`i < k` and `k ≠ j` separate `i` from `j` in `G`, then the entry `(j, i)` of the Cholesky factor
of `A` is zero. -/
theorem cholesky_eq_zero_of_isVertexSetSeparator {n : ℕ} (A : PosDefMatrix n)
    {G : SimpleGraph (Fin n)}
    (hAG : ∀ k l, k ≠ l → ¬G.Adj k l → (A.val : Matrix (Fin n) (Fin n) ℝ) k l = 0) {i j : Fin n}
    (hS : G.IsVertexSetSeparator {k | i < k ∧ k ≠ j} {i} {j}) : (cholesky A).val j i = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_contra h
    exact not_filledGraph_adj_of_isVertexSetSeparator hS (by simp) (by simp)
      (fun _ hv ↦ Or.inl hv.1) (filledGraph_mono (Matrix.matrixGraph_le_iff.2 hAG)
        (cholesky_ne_zero_adj_filledGraph A hij h).symm)
  · -- the walk of length `0` at `i` avoids the separator
    obtain ⟨v, hv, hvi, -⟩ := hS.exists_mem_support rfl rfl .nil
    exact absurd hvi (by simp_all)
  · exact (cholesky A).property.1 hji

/-- **The Cholesky factor keeps the bandwidth** (Rue–Held, Theorem 2.9). If the positive definite
real matrix `A` has lower bandwidth `p`, that is `A l k = 0` whenever `l > k + p`, then so has its
Cholesky factor. -/
theorem cholesky_eq_zero_of_bandwidth {n p : ℕ} (A : PosDefMatrix n)
    (hA : ∀ k l : Fin n, (k : ℕ) + p < l → (A.val : Matrix (Fin n) (Fin n) ℝ) l k = 0)
    {i j : Fin n} (hij : (i : ℕ) + p < j) : (cholesky A).val j i = 0 := by
  by_contra h
  -- by symmetry of `A`, the graph of `A` joins only indices at most `p` apart
  have hband (k l : Fin n)
      (hkl : (Matrix.matrixGraph (A.val : Matrix (Fin n) (Fin n) ℝ)).Adj k l) :
      (k : ℕ) ≤ l + p := by
    by_contra hlt
    have hlk := hA l k (by lia)
    have hkl' : (A.val : Matrix (Fin n) (Fin n) ℝ) l k = 0 := by
      rw [← A.property.isHermitian.apply l k, hlk, star_zero]
    rcases (Matrix.matrixGraph_adj.1 hkl).2 with h' | h'
    · exact h' hlk
    · exact h' hkl'
  have := val_le_add_of_filledGraph_adj hband
    (cholesky_ne_zero_adj_filledGraph A (Fin.lt_def.2 (by lia)) h)
  lia

/-- For a positive definite real matrix with nonpositive off-diagonal entries, the nonzero
entries below the diagonal of its Cholesky factor correspond exactly to filled graph edges. -/
theorem cholesky_ne_zero_iff_adj_filledGraph {n : ℕ} (A : PosDefMatrix n)
    (hA : ∀ i j, i ≠ j → (A.val : Matrix (Fin n) (Fin n) ℝ) i j ≤ 0)
    {i j : Fin n} (hji : j < i) :
    (cholesky A).val i j ≠ 0 ↔
      (Matrix.matrixGraph (A.val : Matrix (Fin n) (Fin n) ℝ)).filledGraph.Adj i j := by
  have hpos := A.property
  -- the Cholesky entry is the multiplier `gaussReduced A j i j / gaussPivot A j`, scaled
  have hpiv := Matrix.PosDef.gaussPivot_pos hpos
  rw [filledGraph_adj_iff_eliminationGraph_adj hji.le, cholesky_coe, Matrix.mul_diagonal,
    mul_ne_zero_iff, ← Matrix.PosDef.gaussLower_eq_ldlLower hpos,
    Matrix.gaussLower_apply_of_lt _ hji, div_ne_zero_iff]
  simp only [(hpiv j).ne', ne_eq, not_false_eq_true, and_true,
    Real.sqrt_ne_zero'.2 (LDL.diagEntries_pos _ j)]
  refine Matrix.gaussReduced_apply_ne_zero_iff hA ?_ (fun v _ ↦ hpiv v) hji.ne'
    (Fin.le_def.1 hji.le)
  intro i j hij
  rw [Matrix.matrixGraph_adj, ← hpos.isHermitian.apply i j, star_trivial]
  simp [hij]

/-- **The filled graph is attained.** Every graph `G` on `Fin n` is the graph of a positive
definite real matrix whose Cholesky factor has a nonzero entry `(i, j)`, `j < i`, exactly at the
edges of the filled graph of `G`. The matrix `I + L(G)`, with `L(G)` the Laplacian, will do: its
entries off the diagonal are nonpositive, so elimination never cancels. -/
theorem exists_posDefMatrix_cholesky_pattern {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ A : PosDefMatrix n, Matrix.matrixGraph (A.val : Matrix (Fin n) (Fin n) ℝ) = G ∧
      ∀ i j, j < i → ((cholesky A).val i j ≠ 0 ↔ G.filledGraph.Adj i j) := by
  classical
  have hpos : (1 + G.lapMatrix ℝ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (posSemidef_lapMatrix (R := ℝ) G)
  -- off the diagonal, `I + L(G)` is minus the adjacency matrix
  have hoff (i j : Fin n) (hij : i ≠ j) : (1 + G.lapMatrix ℝ) i j = -G.adjMatrix ℝ i j := by
    rw [Matrix.add_apply, Matrix.one_apply_ne hij, G.lapMatrix_apply_of_ne hij, zero_add]
  have hG (i j : Fin n) (hij : i ≠ j) : (1 + G.lapMatrix ℝ) i j ≠ 0 ↔ G.Adj i j := by
    simp [hoff i j hij]
  let A : PosDefMatrix n :=
    ⟨⟨1 + G.lapMatrix ℝ, Matrix.isHermitian_iff_isSelfAdjoint.1 hpos.isHermitian⟩, hpos⟩
  have hgraph : Matrix.matrixGraph (A.val : Matrix (Fin n) (Fin n) ℝ) = G := by
    ext i j
    rw [Matrix.matrixGraph_adj]
    exact ⟨fun ⟨hij, h⟩ ↦ h.elim (hG i j hij).1 fun h ↦ ((hG j i hij.symm).1 h).symm,
      fun h ↦ ⟨h.ne, Or.inl ((hG i j h.ne).2 h)⟩⟩
  refine ⟨A, hgraph, fun i j hji ↦ ?_⟩
  rw [← hgraph]
  exact cholesky_ne_zero_iff_adj_filledGraph A
    (fun i j hij ↦ (hoff i j hij).trans_le (neg_nonpos.2 (G.adjMatrix_apply_nonneg i j))) hji

/-- **Relabelling a Cholesky factorization.** Let `B` be the positive definite real matrix `A`
with its rows and columns relabelled by a permutation `σ`, so that `B (σ i) (σ j) = A i j`. Then
the Cholesky factor of `B` is the Cholesky factor of `A` relabelled by `σ` exactly when `σ` keeps
the order of the indices of every nonzero entry below the diagonal of the Cholesky factor of
`A`. -/
theorem cholesky_eq_reindex_iff {n : ℕ} {A B : PosDefMatrix n} {σ : Equiv.Perm (Fin n)}
    (hB : (B.val : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.reindex σ σ (A.val : Matrix (Fin n) (Fin n) ℝ)) :
    (cholesky B).val = Matrix.reindex σ σ (cholesky A).val ↔
      ∀ i j, j < i → (cholesky A).val i j ≠ 0 → σ j < σ i := by
  refine ⟨fun h i j hji hij ↦ ?_, fun hσ ↦ ?_⟩
  · -- the entry `(σ i, σ j)` of the lower triangular factor of `B` is nonzero
    refine (σ.injective.ne hji.ne').lt_of_le' (not_lt.1 fun hlt ↦ hij ?_)
    simpa [h] using (cholesky B).property.1 hlt
  · -- the relabelled factor is lower triangular with positive diagonal, and squares to `B`
    have hlow : (Matrix.reindex σ σ (cholesky A).val).IsLowerTriangular := by
      intro a b hab
      replace hab : σ (σ.symm a) < σ (σ.symm b) := by simpa using hab
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases lt_trichotomy (σ.symm a) (σ.symm b) with hlt | heq | hgt
      · exact (cholesky A).property.1 hlt
      · exact absurd (heq ▸ hab) (lt_irrefl _)
      · by_contra hne
        exact (hσ _ _ hgt hne).asymm hab
    let L : PosDiagLowerTriangular n :=
      ⟨Matrix.reindex σ σ (cholesky A).val, hlow, fun a ↦ (cholesky A).property.2 (σ.symm a)⟩
    refine congrArg Subtype.val (eq_cholesky_of_mul_transpose_self_eq B L ?_).symm
    simp only [L, hB, Matrix.reindex_apply]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, cholesky_mul_transpose]

/-- **Equivalent reorderings, matrix form.** If a permutation `σ` numbers every vertex of the
elimination tree of `matrixGraph A` before its parent, as a postordering of the tree does, then
the Cholesky factor of the relabelled matrix `B`, with `B (σ i) (σ j) = A i j`, is the Cholesky
factor of `A` relabelled by `σ`. In particular `B` has the relabelled Cholesky pattern. -/
theorem cholesky_eq_reindex_of_isTopological {n : ℕ} {A B : PosDefMatrix n}
    {σ : Equiv.Perm (Fin n)}
    (hB : (B.val : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.reindex σ σ (A.val : Matrix (Fin n) (Fin n) ℝ))
    (hσ : ∀ i j,
      (Matrix.matrixGraph (A.val : Matrix (Fin n) (Fin n) ℝ)).IsEtreeParent j i → σ j < σ i) :
    (cholesky B).val = Matrix.reindex σ σ (cholesky A).val :=
  -- by Liu's theorem `σ` keeps the order along the filled graph, which carries the factor
  (cholesky_eq_reindex_iff hB).2 fun i j hji hij ↦
    forall_isEtreeParent_lt_iff.1 hσ j i hji (cholesky_ne_zero_adj_filledGraph A hji hij).symm

open Finset in
/-- **Fill counts.** A reordering by a topological ordering `σ` of the elimination tree of
`matrixGraph A` does not change the number of nonzero entries of the Cholesky factor. -/
theorem card_cholesky_ne_zero_of_isTopological {n : ℕ} {A B : PosDefMatrix n}
    {σ : Equiv.Perm (Fin n)}
    (hB : (B.val : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.reindex σ σ (A.val : Matrix (Fin n) (Fin n) ℝ))
    (hσ : ∀ i j,
      (Matrix.matrixGraph (A.val : Matrix (Fin n) (Fin n) ℝ)).IsEtreeParent j i → σ j < σ i) :
    #{p : Fin n × Fin n | (cholesky B).val p.1 p.2 ≠ 0} =
      #{p : Fin n × Fin n | (cholesky A).val p.1 p.2 ≠ 0} := by
  refine card_equiv (σ.symm.prodCongr σ.symm) fun p ↦ ?_
  simp [cholesky_eq_reindex_of_isTopological hB hσ]

end TauCeti
