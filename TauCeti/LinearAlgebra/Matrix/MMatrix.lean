/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Entrywise nonnegative inverses of Z-matrices

A square matrix over an ordered ring whose off-diagonal entries are nonpositive is a *Z-matrix*;
an invertible Z-matrix whose inverse is entrywise nonnegative is a *nonsingular M-matrix*. These
matrices are the subject of the comparison theory of regular splittings `A = M - N`, in which the
first part `M` is required to have an entrywise nonnegative inverse.

This file proves two elementary facts about them, both read off from the identity
`A * A⁻¹ = 1` one row at a time.

* The diagonal entries of a nonsingular M-matrix are positive: in row `i`,
  `A i i * A⁻¹ i i = 1 - ∑ k ≠ i, A i k * A⁻¹ k i ≥ 1`.
* A lower triangular Z-matrix with nonnegative diagonal has an entrywise nonnegative inverse.
  When it is invertible its diagonal entries are positive, and forward substitution in the
  equation `T * T⁻¹ = 1` shows, by induction on the row, that every entry of `T⁻¹` is
  nonnegative. Otherwise its inverse is Mathlib's junk value `0`.

The second fact makes `D + ω • L` the first part of a regular splitting, where `D` and `L` are the
diagonal and the strictly lower triangular part of a Z-matrix with positive diagonal and
`0 ≤ ω`; this is the splitting of the successive over-relaxation method.

## Main results

* `Matrix.diag_pos_of_inv_nonneg`: an invertible Z-matrix with entrywise nonnegative
  inverse has positive diagonal entries.
* `Matrix.IsLowerTriangular.inv_apply_nonneg`: a lower triangular Z-matrix with nonnegative
  diagonal has an entrywise nonnegative inverse.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  Theorem 1.32, p. 31, for the positivity of the diagonal.
-/

public section

open Finset

namespace Matrix

variable {ι R : Type*} [Fintype ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- An invertible matrix with nonpositive off-diagonal entries and entrywise nonnegative inverse
(a nonsingular M-matrix) has positive diagonal entries. -/
theorem diag_pos_of_inv_nonneg [DecidableEq ι] {A : Matrix ι ι R}
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) (hAu : IsUnit A) (hAinv : ∀ i j, 0 ≤ A⁻¹ i j) (i : ι) :
    0 < A i i := by
  have hrow := congrFun₂ (mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hAu)) i i
  rw [Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ i), one_apply_eq] at hrow
  have hsum : ∑ k ∈ univ.erase i, A i k * A⁻¹ k i ≤ 0 := sum_nonpos fun k hk ↦
    mul_nonpos_of_nonpos_of_nonneg (hA i k (ne_of_mem_erase hk).symm) (hAinv k i)
  by_contra! h
  linarith [mul_nonpos_of_nonpos_of_nonneg h (hAinv i i)]

/-- A lower triangular matrix with nonnegative diagonal and nonpositive off-diagonal entries has
an entrywise nonnegative inverse. -/
theorem IsLowerTriangular.inv_apply_nonneg [LinearOrder ι] {T : Matrix ι ι R}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i, 0 ≤ T i i) (hoff : ∀ i j, i ≠ j → T i j ≤ 0)
    (i j : ι) : 0 ≤ T⁻¹ i j := by
  by_cases hdet : IsUnit T.det
  swap
  · rw [nonsing_inv_apply_not_isUnit _ hdet, Matrix.zero_apply]
  -- The diagonal entries are units, as their product is the determinant, so they are positive.
  have hprod : IsUnit (∏ k, T k k) := by rwa [← det_of_isLowerTriangular T hT]
  have hpos : ∀ k, 0 < T k k := fun k ↦
    (hdiag k).lt_of_ne' (IsUnit.prod_univ_iff.mp hprod k).ne_zero
  -- Forward substitution: row `i` of `T * T⁻¹ = 1` determines `T⁻¹ i j` from the rows above.
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hrow := congrFun₂ (mul_nonsing_inv T hdet) i j
    rw [Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ i)] at hrow
    have hsum : ∑ k ∈ univ.erase i, T i k * T⁻¹ k j ≤ 0 := sum_nonpos fun k hk ↦ by
      obtain hlt | hgt := (ne_of_mem_erase hk).lt_or_gt
      · exact mul_nonpos_of_nonpos_of_nonneg (hoff i k (ne_of_mem_erase hk).symm) (ih k hlt)
      · rw [hT hgt, zero_mul]
    have hone : (0 : R) ≤ (1 : Matrix ι ι R) i j := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    exact (mul_nonneg_iff_of_pos_left (hpos i)).1 (by linarith)

end Matrix
