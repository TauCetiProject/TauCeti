/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IrreduciblyDiagDominant
public import TauCeti.NumericalAnalysis.FiniteDifference.FivePoint.Matrix
import Mathlib.Combinatorics.SimpleGraph.Prod
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# The five-point matrix is an M-matrix

The five-point matrix `fivePointMatrix N` of `-Δ_h` on the `(N - 1)²` interior points of the unit
square has diagonal entries `4 N²` and off-diagonal entries `-N²` between nearest neighbours. Its
row sums are `N²` times the number of neighbours that are missing at the boundary, so every row is
weakly diagonally dominant, and the rows of points next to the boundary strictly. The grid graph of
the interior points is connected. Hence, for `N ≥ 2`, the matrix is irreducibly diagonally dominant
and, by `Matrix.isUnit_and_inv_pos_of_isIrreduciblyDiagDominant`, a nonsingular M-matrix whose
inverse has only positive entries.

For `N ≤ 1` there are no interior points. The matrix is then empty and has no strictly dominant row.

## Main results

* `TauCeti.sum_fivePointMatrix_apply`: the row sums of the five-point matrix.
* `TauCeti.isIrreduciblyDiagDominant_fivePointMatrix_iff`: it is irreducibly diagonally dominant if
  and only if `2 ≤ N`.
* `TauCeti.fivePointMatrix_isMMatrix`: for `N ≥ 2` it is a symmetric nonsingular M-matrix with an
  entrywise positive inverse.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed.,
  Applied Mathematical Sciences 95, Springer, 2016, Section 3.1 and Appendix C.
-/

public section

open Matrix SimpleGraph

namespace TauCeti

variable {N : ℕ}

/-- The five-point matrix is symmetric. -/
theorem isSymm_fivePointMatrix (N : ℕ) : (fivePointMatrix N).IsSymm := by
  ext p q
  simp only [transpose_apply, fivePointMatrix_apply]
  grind

/-- The off-diagonal entries of the five-point matrix are nonpositive. -/
theorem fivePointMatrix_apply_nonpos {p q : Fin (N - 1) × Fin (N - 1)} (hpq : p ≠ q) :
    fivePointMatrix N p q ≤ 0 := by
  rw [fivePointMatrix_apply, ite_eq_right hpq]
  split_ifs <;> simp

/-- The row sums of the five-point matrix: `4 N²`, less `N²` for each of the four neighbours that
is an interior point. -/
theorem sum_fivePointMatrix_apply (N : ℕ) (p : Fin (N - 1) × Fin (N - 1)) :
    ∑ q, fivePointMatrix N p q = (N : ℝ) ^ 2 *
      ((2 + (if 0 < p.1.val then -1 else 0) + if p.1.val + 1 < N - 1 then -1 else 0) +
        (2 + (if 0 < p.2.val then -1 else 0) + if p.2.val + 1 < N - 1 then -1 else 0)) := by
  simp only [fivePointMatrix_def, Matrix.smul_apply, Matrix.add_apply, kronecker,
    kroneckerMap_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← sum_tridiagonalToeplitz_apply]
  simp

/-- The row sums of the five-point matrix are nonnegative. -/
theorem sum_fivePointMatrix_apply_nonneg (N : ℕ) (p : Fin (N - 1) × Fin (N - 1)) :
    0 ≤ ∑ q, fivePointMatrix N p q := by
  rw [sum_fivePointMatrix_apply]
  refine mul_nonneg (sq_nonneg _) ?_
  split_ifs <;> norm_num

/-- The entries of the five-point matrix between nearest neighbours on the grid are not zero. -/
private theorem fivePointMatrix_apply_ne_zero {p q : Fin (N - 1) × Fin (N - 1)}
    (h : (pathGraph (N - 1) □ pathGraph (N - 1)).Adj p q) : fivePointMatrix N p q ≠ 0 := by
  have hN : N ≠ 0 := by have := p.1.isLt; omega
  rw [fivePointMatrix_apply, ite_eq_right h.ne, ite_eq_left]
  · simpa using hN
  · simp only [boxProd_adj, pathGraph_adj] at h
    tauto

/-- The pattern of the five-point matrix is irreducible, because the grid graph of the interior
points is connected. For `N ≤ 1` there are no interior points and this holds trivially. -/
theorem isIrreducible_map_norm_fivePointMatrix (N : ℕ) :
    ((fivePointMatrix N).map norm).IsIrreducible := by
  refine (isIrreducible_iff_forall_transGen (by simp)).2 fun p q ↦ ?_
  have hN : N ≠ 0 := by have := p.1.isLt; omega
  have hreach := (reachable_iff_reflTransGen p q).1
    ((preconnected_pathGraph (N - 1)).boxProd (preconnected_pathGraph (N - 1)) p q)
  -- The positive diagonal entry at `p` makes the chain nonempty also when `p = q`.
  refine Relation.TransGen.head' (b := p) (by simpa [sq_pos_iff] using hN)
    (Relation.ReflTransGen.mono (fun a b hab ↦ ?_) _ _ hreach)
  simpa using fivePointMatrix_apply_ne_zero hab

/-- In every row of the five-point matrix the diagonal entry is the sum of the absolute values of
the off-diagonal entries plus the row sum. -/
private theorem norm_fivePointMatrix_apply_self (p : Fin (N - 1) × Fin (N - 1)) :
    ‖fivePointMatrix N p p‖ =
      ∑ q ∈ Finset.univ.erase p, ‖fivePointMatrix N p q‖ + ∑ q, fivePointMatrix N p q := by
  have h : ∑ q ∈ Finset.univ.erase p, ‖fivePointMatrix N p q‖ =
      -∑ q ∈ Finset.univ.erase p, fivePointMatrix N p q := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q hq ↦
      Real.norm_of_nonpos (fivePointMatrix_apply_nonpos (Finset.ne_of_mem_erase hq).symm)
  rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), Real.norm_of_nonneg (by simp)]
  ring

/-- The five-point matrix is irreducibly diagonally dominant if and only if there is an interior
grid point, that is, `2 ≤ N`. -/
theorem isIrreduciblyDiagDominant_fivePointMatrix_iff :
    (fivePointMatrix N).IsIrreduciblyDiagDominant ↔ 2 ≤ N := by
  refine ⟨fun h ↦ ?_, fun hN ↦ ⟨isIrreducible_map_norm_fivePointMatrix N, fun p ↦ ?_, ?_⟩⟩
  · obtain ⟨p, -⟩ := h.exists_lt
    have := p.1.isLt
    omega
  · rw [norm_fivePointMatrix_apply_self]
    exact le_add_of_nonneg_right (sum_fivePointMatrix_apply_nonneg N p)
  · -- The corner point has at most two neighbours.
    have h0 : 0 < N - 1 := by omega
    refine ⟨(⟨0, h0⟩, ⟨0, h0⟩), ?_⟩
    rw [norm_fivePointMatrix_apply_self, lt_add_iff_pos_right, sum_fivePointMatrix_apply]
    refine mul_pos (by positivity) ?_
    simp only [lt_self_iff_false, ite_false]
    split_ifs <;> norm_num

/-- **The five-point matrix is an M-matrix.** For `N ≥ 2` the five-point matrix is symmetric with
nonpositive off-diagonal entries, irreducibly diagonally dominant and invertible, and every entry
of its inverse is positive. -/
theorem fivePointMatrix_isMMatrix (N : ℕ) (hN : 2 ≤ N) :
    (fivePointMatrix N).IsSymm ∧ (∀ p q, p ≠ q → fivePointMatrix N p q ≤ 0) ∧
      (fivePointMatrix N).IsIrreduciblyDiagDominant ∧ IsUnit (fivePointMatrix N) ∧
      ∀ p q, 0 < (fivePointMatrix N)⁻¹ p q := by
  have hoff : ∀ p q, p ≠ q → fivePointMatrix N p q ≤ 0 := fun _ _ ↦ fivePointMatrix_apply_nonpos
  have hdom := isIrreduciblyDiagDominant_fivePointMatrix_iff.2 hN
  exact ⟨isSymm_fivePointMatrix N, hoff, hdom,
    isUnit_and_inv_pos_of_isIrreduciblyDiagDominant (by simp) hoff hdom⟩

end TauCeti
