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

* `TauCeti.isIrreduciblyDiagDominant_fivePointMatrix_iff`: it is irreducibly diagonally dominant if
  and only if `2 ≤ N`.
* `TauCeti.inv_fivePointMatrix_apply_pos`: every inverse entry is positive.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed.,
  Applied Mathematical Sciences 95, Springer, 2016, Section 3.1 and Appendix C.
-/

public section

open Matrix SimpleGraph

namespace TauCeti

variable {N : ℕ}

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

/-- The five-point matrix is irreducibly diagonally dominant if and only if there is an interior
grid point, that is, `2 ≤ N`. -/
theorem isIrreduciblyDiagDominant_fivePointMatrix_iff :
    (fivePointMatrix N).IsIrreduciblyDiagDominant ↔ 2 ≤ N := by
  have hrow (p : Fin (N - 1) × Fin (N - 1)) :=
    norm_apply_self_eq_sum_norm_add_sum (A := fivePointMatrix N) (i := p) (by simp)
      fun q hq ↦ fivePointMatrix_apply_nonpos hq.symm
  refine ⟨fun h ↦ ?_, fun hN ↦ ⟨isIrreducible_map_norm_fivePointMatrix N, fun p ↦ ?_, ?_⟩⟩
  · obtain ⟨p, -⟩ := h.exists_lt
    have := p.1.isLt
    omega
  · rw [hrow]
    exact le_add_of_nonneg_right (sum_fivePointMatrix_apply_nonneg N p)
  · -- The corner point has at most two neighbours.
    have h0 : 0 < N - 1 := by omega
    refine ⟨(⟨0, h0⟩, ⟨0, h0⟩), ?_⟩
    rw [hrow, lt_add_iff_pos_right, sum_fivePointMatrix_apply]
    refine mul_pos (by positivity) ?_
    simp only [lt_self_iff_false, ite_false]
    split_ifs <;> norm_num

/-- Every entry of the inverse of the five-point matrix is positive. (For `N ≤ 1` there are no
entries.) -/
theorem inv_fivePointMatrix_apply_pos (p q : Fin (N - 1) × Fin (N - 1)) :
    0 < (fivePointMatrix N)⁻¹ p q := by
  have hN : 2 ≤ N := by have := p.1.isLt; omega
  exact (isUnit_and_inv_pos_of_isIrreduciblyDiagDominant (by simp)
    (fun _ _ ↦ fivePointMatrix_apply_nonpos)
    (isIrreduciblyDiagDominant_fivePointMatrix_iff.2 hN)).2 p q

end TauCeti
