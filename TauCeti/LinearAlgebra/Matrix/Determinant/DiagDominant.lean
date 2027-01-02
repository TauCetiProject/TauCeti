/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Strictly diagonally dominant matrices over an ordered ring

A square matrix over a linearly ordered commutative ring, for example over `ℤ`, has nonzero
determinant if in each row the absolute value of the diagonal entry is greater than the sum of the
absolute values of the other entries, or if this holds in each column. Mathlib has this for normed
fields (`det_ne_zero_of_sum_row_lt_diag` and `det_ne_zero_of_sum_col_lt_diag`).

## Main results

* `Matrix.det_ne_zero_of_sum_row_abs_lt_abs_diag`: the determinant of a matrix which is strictly
  diagonally dominant by rows is not zero;
* `Matrix.det_ne_zero_of_sum_col_abs_lt_abs_diag`: the same for columns.
-/

public section

open Finset

namespace Matrix

/-- A square matrix over a linearly ordered commutative ring which is strictly diagonally dominant
by rows has nonzero determinant. -/
theorem det_ne_zero_of_sum_row_abs_lt_abs_diag {n S : Type*} [Fintype n] [DecidableEq n]
    [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] {A : Matrix n n S}
    (h : ∀ i, ∑ j ∈ univ.erase i, |A i j| < |A i i|) : A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv₀, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv₀
  have : Nonempty n := ⟨j₀⟩
  -- In the row `i` where `|v i|` is maximal, the diagonal term is too large to be cancelled.
  obtain ⟨i, hi⟩ := Finite.exists_max fun j ↦ |v j|
  have hpos : 0 < |v i| := (abs_pos.2 hj₀).trans_le (hi j₀)
  have hrow : A i i * v i = -∑ j ∈ univ.erase i, A i j * v j := by
    rw [eq_neg_iff_add_eq_zero, add_sum_erase _ (fun j ↦ A i j * v j) (mem_univ i)]
    simpa only [mulVec, dotProduct, Pi.zero_apply] using congrFun hv i
  refine (mul_lt_mul_of_pos_right (h i) hpos).not_ge ?_
  calc |A i i| * |v i| = |∑ j ∈ univ.erase i, A i j * v j| := by rw [← abs_mul, hrow, abs_neg]
    _ ≤ ∑ j ∈ univ.erase i, |A i j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ univ.erase i, |A i j| * |v i| := sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hi j) (abs_nonneg _)
    _ = (∑ j ∈ univ.erase i, |A i j|) * |v i| := (sum_mul _ _ _).symm

/-- A square matrix over a linearly ordered commutative ring which is strictly diagonally dominant
by columns has nonzero determinant. -/
theorem det_ne_zero_of_sum_col_abs_lt_abs_diag {n S : Type*} [Fintype n] [DecidableEq n]
    [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] {A : Matrix n n S}
    (h : ∀ j, ∑ i ∈ univ.erase j, |A i j| < |A j j|) : A.det ≠ 0 := by
  rw [← det_transpose]
  exact det_ne_zero_of_sum_row_abs_lt_abs_diag h

end Matrix
