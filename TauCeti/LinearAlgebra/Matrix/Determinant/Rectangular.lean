/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants of rectangular products

Multilinearity of the determinant in its rows expands `det (A * B)`, for a rectangular middle
factor, as a weighted sum of determinants of row selections of `B`. When the middle index type
is strictly smaller, every such row selection repeats a row, so the product has determinant
zero over any commutative ring; no field or rank theory is needed. This also handles oversized
minors of pairing matrices.

## Main results

* `Matrix.det_mul_eq_sum_prod_mul_det_submatrix`: the expansion of `det (A * B)` for a
  rectangular middle factor, as a sum over maps into the middle index type.
* `Matrix.det_mul_eq_zero_of_card_lt`: a square matrix factoring through a strictly smaller
  index type has determinant zero.
-/

public section

namespace Matrix

variable {ι m R : Type*} [CommRing R]

/-- **The determinant of a product through a rectangular middle factor.** For `A : ι × m` and
`B : m × ι`, the determinant of `A * B` is the sum, over all maps `f : ι → m`, of
`∏ i, A i (f i)` times the determinant of `B.submatrix f id`. This is multilinearity of the
determinant in the rows of `A * B`; after the repeated-row terms vanish, grouping the injective
terms by the image of `f` gives the Cauchy–Binet formula. -/
theorem det_mul_eq_sum_prod_mul_det_submatrix [Fintype ι] [DecidableEq ι] [Fintype m]
    (A : Matrix ι m R) (B : Matrix m ι R) :
    (A * B).det = ∑ f : ι → m, (∏ i, A i (f i)) * (B.submatrix f id).det := by
  have hrows : (A * B : ι → ι → R) = fun i ↦ ∑ j, A i j • (B j : ι → R) := by
    funext i
    rw [Matrix.mul_apply_eq_vecMul, Matrix.vecMul_eq_sum]
  have hsum := (detRowAlternating (R := R) (n := ι)).toMultilinearMap.map_sum
    (fun i j ↦ A i j • (B j : ι → R))
  simp only [AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ] at hsum
  rw [det, hrows, hsum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [smul_eq_mul, det]
  -- `B.submatrix f id` is the matrix whose rows are the `B (f i)`
  congr 2

/-- A square matrix factoring through a strictly smaller finite index type has determinant
zero, over any commutative ring. -/
theorem det_mul_eq_zero_of_card_lt [Fintype ι] [Fintype m] [DecidableEq ι]
    (M : Matrix ι m R) (N : Matrix m ι R)
    (h : Fintype.card m < Fintype.card ι) : (M * N).det = 0 := by
  rw [det_mul_eq_sum_prod_mul_det_submatrix]
  apply Finset.sum_eq_zero
  intro f _
  have hdet : (N.submatrix f id).det = 0 := by
    have hnot : ¬ Function.Injective f := Fintype.not_injective_of_card_lt f h
    rw [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨i, j, hfi, hij⟩ := hnot
    refine Matrix.det_zero_of_row_eq hij ?_
    ext k
    simp only [Matrix.submatrix_apply, id_eq, hfi]
  rw [hdet, mul_zero]

end Matrix
