/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily

/-!
# Gram determinants under a change of family: worked cases

For `w i = ∑ j, U i j • v j`, the Gram determinant of `w` is `(det U) ^ 2` times that of `v` over
`ℝ`, and `‖det U‖ ^ 2` times it over `ℂ` (`Matrix.det_gram_matrix_smul`,
`Matrix.det_gram_sum_smul`). The examples below compute both sides in small cases:

* the lower shear `[[1, 0], [1, 1]]` applied to an orthonormal pair gives the Gram matrix
  `[[1, 1], [1, 2]]` of determinant `1`;
* the scaling `2 • 1` multiplies the Gram determinant by `16 = (det U) ^ 2`, not by `det U = 4`;
* a dependent family `(x, x)` has Gram determinant `0` before and after any change of family;
* over the empty index type both Gram determinants and `det U` equal `1`;
* over `ℂ`, the change `U = [[i]]` of a unit vector has Gram matrix
  `U.map conj * gram ℂ v * Uᵀ = 1`, so the factor is `‖i‖ ^ 2 = 1`; the real formula, with the
  factor `i ^ 2 = -1`, does not carry over.

The real cases hold for any orthonormal pair in any real inner product space, with no hypothesis on
its dimension.
-/

open Matrix

section Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The lower shear `U = [[1, 0], [1, 1]]` sends an orthonormal pair `(v 0, v 1)` to
`(v 0, v 0 + v 1)`, whose Gram matrix is `[[1, 1], [1, 2]]`. Its determinant `1` is
`(det U) ^ 2 = 1` times the Gram determinant `1` of `v`. -/
example {v : Fin 2 → E} (hv : Orthonormal ℝ v) :
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
    (fun i ↦ ∑ j, U i j • v j) = ![v 0, v 0 + v 1] ∧
      gram ℝ (fun i ↦ ∑ j, U i j • v j) = !![1, 1; 1, 2] ∧
      (gram ℝ (fun i ↦ ∑ j, U i j • v j)).det = 1 ∧ U.det ^ 2 * (gram ℝ v).det = 1 := by
  intro U
  have hg : gram ℝ v = 1 := gram_eq_one_iff_orthonormal.mpr hv
  refine ⟨funext fun i ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [U, Fin.sum_univ_two]
  · rw [gram_sum_smul, hg, Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> norm_num [U, Fin.sum_univ_two]
  · rw [det_gram_matrix_smul, hg]
    simp [U, det_fin_two]
  · simp [U, hg, det_fin_two]

/-- The scaling `U = 2 • 1` of an orthonormal pair has Gram matrix `4 • 1` and Gram determinant
`16 = (det U) ^ 2`; a formula with `det U = 4` in place of `(det U) ^ 2` would give `4`. -/
example {v : Fin 2 → E} (hv : Orthonormal ℝ v) :
    let U : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    gram ℝ (fun i ↦ ∑ j, U i j • v j) = (4 : ℝ) • 1 ∧
      (gram ℝ (fun i ↦ ∑ j, U i j • v j)).det = 16 ∧ U.det ^ 2 * (gram ℝ v).det = 16 ∧
      U.det * (gram ℝ v).det = 4 := by
  intro U
  have hg : gram ℝ v = 1 := gram_eq_one_iff_orthonormal.mpr hv
  have hU : U.det = 4 := by norm_num [U, det_fin_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gram_sum_smul, hg, Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> norm_num [U, Fin.sum_univ_two]
  · rw [det_gram_matrix_smul, hg, hU]
    norm_num
  · rw [hg, hU]
    norm_num
  · rw [hg, hU]
    norm_num

/-- For the dependent family `(x, x)` the Gram determinant is `0`, and so is the Gram determinant
of every family obtained from it by a change of family `U`. -/
example (x : E) (U : Matrix (Fin 2) (Fin 2) ℝ) :
    (gram ℝ ![x, x]).det = 0 ∧ (gram ℝ (fun i ↦ ∑ j, U i j • ![x, x] j)).det = 0 := by
  have h : (gram ℝ ![x, x]).det = 0 := by simp [det_fin_two, gram_apply]
  exact ⟨h, by rw [det_gram_matrix_smul, h, mul_zero]⟩

/-- Over the empty index type both Gram determinants and `det U` are the empty determinant `1`. -/
example (U : Matrix (Fin 0) (Fin 0) ℝ) (v : Fin 0 → E) :
    (gram ℝ (fun i ↦ ∑ j, U i j • v j)).det = 1 ∧ (gram ℝ v).det = 1 ∧ U.det = 1 := by
  simp

end Real

section Complex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Complex

/-- Over `ℂ`, the change `U = [[i]]` sends a unit vector `x` to `i • x`. Its Gram matrix is
`U.map conj * gram ℂ ![x] * Uᵀ = [[conj i * i]] = 1`, so the factor in
`Matrix.det_gram_sum_smul` is `‖det U‖ ^ 2 = 1`, while `(det U) ^ 2 = -1` would give `-1`. -/
example {x : F} (hx : ‖x‖ = 1) :
    let U : Matrix (Fin 1) (Fin 1) ℂ := !![I]
    (fun i ↦ ∑ j, U i j • ![x] j) = ![I • x] ∧
      gram ℂ (fun i ↦ ∑ j, U i j • ![x] j) = 1 ∧
      U.map (starRingEnd ℂ) * gram ℂ ![x] * Uᵀ = 1 ∧
      (gram ℂ (fun i ↦ ∑ j, U i j • ![x] j)).det = 1 ∧ ‖U.det‖ ^ 2 = 1 ∧
      U.det ^ 2 * (gram ℂ ![x]).det = -1 := by
  intro U
  have hg : gram ℂ ![x] = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [gram_apply, hx]
  have hU : U.det = I := by simp [U]
  have hw : gram ℂ (fun i ↦ ∑ j, U i j • ![x] j) = 1 := by
    rw [gram_sum_smul, hg, Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i
    fin_cases j
    simp [U]
  refine ⟨funext fun i ↦ ?_, hw, by rw [← gram_sum_smul, hw], ?_, ?_, ?_⟩
  · fin_cases i
    simp [U]
  · rw [det_gram_sum_smul, hU, hg, Complex.norm_I]
    simp
  · rw [hU, Complex.norm_I, one_pow]
  · rw [hU, hg, det_one, I_sq, mul_one]

end Complex
