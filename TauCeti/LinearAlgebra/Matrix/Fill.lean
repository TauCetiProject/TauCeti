/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Chordal.FilledGraph
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.LinearAlgebra.Matrix.GaussianElimination
public import TauCeti.LinearAlgebra.Matrix.SparsityGraph
import TauCeti.Analysis.Matrix.LDL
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
`L 2 1 = 0`.

## Main results

* `Matrix.eliminationGraph_adj_of_gaussReduced_ne_zero`: a nonzero entry `(i, j)`, `i ≠ j`, of
  the matrix after `k` stages of elimination, in the rows and columns not yet eliminated, is an
  edge of the `k`-th elimination graph of `matrixGraph A`.
* `Matrix.IsLU.adj_filledGraph`: **LU fill lies in the filled graph.** Over an integral domain,
  if the proper leading principal minors of `A` are nonzero and `A = L * U` is an LU
  factorization, then a nonzero `L i j` or `U j i` with `j < i` is an edge of the filled graph of
  `matrixGraph A`.
* `TauCeti.cholesky_ne_zero_adj_filledGraph`: **Cholesky fill.** A nonzero entry below the
  diagonal of the Cholesky factor of a positive definite real matrix is an edge of the filled
  graph.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, (4.12.2),
  p. 276.
* T. A. Davis, S. Rajamanickam and W. M. Sid-Lakhdar, *A survey of direct methods for sparse
  linear systems*, Acta Numerica 25 (2016), 383–566, Section 4, p. 395.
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

end TauCeti
