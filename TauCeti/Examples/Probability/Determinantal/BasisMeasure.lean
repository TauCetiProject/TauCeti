/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.BasisMeasure
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.LinearAlgebra.Matrix.Gram.Basic

/-!
# Determinantal measures on the bases of small matrices

The determinantal measure `Matrix.basisMeasure` and the projection `Q = Aᵀ (A Aᵀ)⁻¹ A` for four
matrices `A`.

* A matrix without rows: the only basis is the empty set, and the expectation of
  `∏_{e ∈ S} ([e ∈ B] + x_e)` is `∏_{e ∈ S} x_e`.
* One row `(1, 1)`: each column is the basis with probability `1/2`, all entries of `Q` are `1/2`,
  and no basis contains both columns.
* The `3 × 4` matrix with columns `δ₀`, `δ₁`, `δ₂` and `δ₀ + δ₁ + δ₂`: the total weight is `4`, the
  two bases containing the columns `0` and `1` have probability `1/4` each, and the principal minor
  of `Q` on these columns is `(3/4)² - (-1/4)² = 1/2`.
* Two equal rows `(1, 1)`: the measure is zero. The determinantal formula fails for the empty set of
  columns, as the empty minor is `1`, so linear independence of the rows cannot be dropped.
-/

public section

open Finset MeasureTheory Matrix

namespace TauCeti.Examples.BasisMeasure

/-! ### A matrix without rows -/

/-- For a matrix without rows, the random basis is empty. -/
theorem basisMeasure_fin_zero {E : Type*} [Finite E] (A : Matrix (Fin 0) E ℝ) :
    A.basisMeasure = Measure.dirac ∅ := by
  cases nonempty_fintype E
  simp [basisMeasure_eq_sum]

/-- For a matrix without rows, the determinantal formula in generating form reads
`∏_{e ∈ S} x_e = det (diag x)_{S, S}`. -/
theorem integral_basisMeasure_fin_zero {E : Type*} [Finite E] [DecidableEq E]
    (A : Matrix (Fin 0) E ℝ) (S : Finset E) (x : E → ℝ) :
    ∫ B, ∏ e ∈ S, ((if e ∈ B then 1 else 0) + x e) ∂A.basisMeasure = ∏ e ∈ S, x e := by
  simp [basisMeasure_fin_zero]

/-! ### One row -/

/-- The matrix with the single row `(1, 1)`. -/
def oneRow : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

private theorem transpose_oneRow : oneRowᵀ = !![1; 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The projection onto the line spanned by `(1, 1)` has all its entries equal to `1/2`. -/
theorem oneRow_projection :
    oneRowᵀ * (oneRow * oneRowᵀ)⁻¹ * oneRow = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
  have hinv : (oneRow * oneRowᵀ)⁻¹ = !![1 / 2] := inv_eq_right_inv <| by
    rw [transpose_oneRow, oneRow]
    ext i j
    fin_cases i, j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv, transpose_oneRow, oneRow]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

/-- Each of the two columns of `(1, 1)` is the random basis with probability `1/2`. -/
theorem basisMeasure_oneRow_mem (e : Fin 2) : oneRow.basisMeasure.real {B | e ∈ B} = 1 / 2 := by
  rw [basisMeasure_real_mem, oneRow_projection]
  fin_cases e <;> rfl

/-- No basis contains both columns of `(1, 1)`: `(1/2)² - (1/2)² = 0`. -/
theorem basisMeasure_oneRow_zero_and_one :
    oneRow.basisMeasure.real {B | 0 ∈ B ∧ 1 ∈ B} = 0 := by
  rw [basisMeasure_real_mem_and_mem _ (by decide), basisMeasure_oneRow_mem,
    basisMeasure_oneRow_mem, oneRow_projection]
  norm_num

/-! ### Three rows and four columns -/

/-- The matrix with columns `δ₀`, `δ₁`, `δ₂` and `δ₀ + δ₁ + δ₂`. Any three of them are a basis. -/
def threeRows : Matrix (Fin 3) (Fin 4) ℝ := !![1, 0, 0, 1; 0, 1, 0, 1; 0, 0, 1, 1]

private theorem transpose_threeRows :
    threeRowsᵀ = !![1, 0, 0; 0, 1, 0; 0, 0, 1; 1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The Gram matrix of the rows of `threeRows`. -/
private theorem threeRows_mul_transpose :
    threeRows * threeRowsᵀ = !![2, 1, 1; 1, 2, 1; 1, 1, 2] := by
  rw [transpose_threeRows, threeRows]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- The total weight of the bases of `threeRows` is `4`. -/
theorem det_threeRows_mul_transpose : (threeRows * threeRowsᵀ).det = 4 := by
  rw [threeRows_mul_transpose, det_fin_three]
  norm_num

/-- The rows of `threeRows` are linearly independent. -/
theorem linearIndependent_threeRows : LinearIndependent ℝ threeRows.row := by
  rw [← det_mul_transpose_ne_zero_iff, det_threeRows_mul_transpose]
  norm_num

/-- The projection onto the row space of `threeRows`. -/
theorem threeRows_projection :
    threeRowsᵀ * (threeRows * threeRowsᵀ)⁻¹ * threeRows =
      !![3 / 4, -1 / 4, -1 / 4, 1 / 4; -1 / 4, 3 / 4, -1 / 4, 1 / 4;
        -1 / 4, -1 / 4, 3 / 4, 1 / 4; 1 / 4, 1 / 4, 1 / 4, 3 / 4] := by
  have hinv : (threeRows * threeRowsᵀ)⁻¹ =
      !![3 / 4, -1 / 4, -1 / 4; -1 / 4, 3 / 4, -1 / 4; -1 / 4, -1 / 4, 3 / 4] :=
    inv_eq_right_inv <| by
      rw [threeRows_mul_transpose]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hinv, transpose_threeRows, threeRows]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]

/-- The Gram matrix of the columns in `B`, as a sum over `B`. -/
private theorem submatrix_mul_transpose_apply {m E : Type*} (A : Matrix m E ℝ) (B : Finset E)
    (i j : m) : (A.submatrix id (fun e : B ↦ (e : E)) *
      (A.submatrix id (fun e : B ↦ (e : E)))ᵀ) i j = ∑ e ∈ B, A i e * A j e := by
  rw [Matrix.mul_apply]
  exact sum_coe_sort B fun e ↦ A i e * A j e

/-- The basis `{0, 1, 2}` of `threeRows` has probability `1/4`. -/
theorem basisMeasure_threeRows_zero_one_two :
    threeRows.basisMeasure.real {{0, 1, 2}} = 1 / 4 := by
  rw [basisMeasure_real_singleton _ (by decide), det_threeRows_mul_transpose, det_fin_three]
  simp only [submatrix_mul_transpose_apply]
  norm_num [threeRows, sum_insert]

/-- The basis `{0, 1, 3}` of `threeRows` has probability `1/4`. -/
theorem basisMeasure_threeRows_zero_one_three :
    threeRows.basisMeasure.real {{0, 1, 3}} = 1 / 4 := by
  rw [basisMeasure_real_singleton _ (by decide), det_threeRows_mul_transpose, det_fin_three]
  simp only [submatrix_mul_transpose_apply]
  norm_num [threeRows, sum_insert]

/-- The random basis of `threeRows` contains the columns `0` and `1` with probability
`(3/4)² - (-1/4)² = 1/2`, the sum of the probabilities of the bases `{0, 1, 2}` and `{0, 1, 3}`. -/
theorem basisMeasure_threeRows_zero_and_one :
    threeRows.basisMeasure.real {B | 0 ∈ B ∧ 1 ∈ B} = 1 / 2 := by
  rw [basisMeasure_real_mem_and_mem _ (by decide), basisMeasure_real_mem, basisMeasure_real_mem,
    threeRows_projection]
  norm_num

/-! ### Linearly dependent rows -/

/-- The matrix with two equal rows `(1, 1)`. -/
def equalRows : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

/-- The rows of `equalRows` are linearly dependent, so its determinantal measure is zero. -/
theorem basisMeasure_equalRows : equalRows.basisMeasure = 0 := by
  rw [basisMeasure_eq_zero_iff, ← det_mul_transpose_ne_zero_iff, not_not, det_mul]
  simp [equalRows, det_fin_two]

/-- Linear independence of the rows is needed in `Matrix.basisMeasure_real_subset_eq_det`: for
`equalRows` and the empty set of columns the probability is `0` and the minor is `1`. -/
theorem basisMeasure_equalRows_empty_subset_ne :
    equalRows.basisMeasure.real {B | ∅ ⊆ B} ≠
      ((equalRowsᵀ * (equalRows * equalRowsᵀ)⁻¹ * equalRows).submatrix
        (fun e : (∅ : Finset (Fin 2)) ↦ (e : Fin 2))
        (fun e : (∅ : Finset (Fin 2)) ↦ (e : Fin 2))).det := by
  simp [basisMeasure_equalRows]

end TauCeti.Examples.BasisMeasure
