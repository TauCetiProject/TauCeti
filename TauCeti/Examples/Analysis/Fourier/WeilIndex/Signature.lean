/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.WeilIndex.Signature

/-!
# Checks for the real Weil index of a binary form

Checks of `Real.weilIndex` for the character `𝐞 (t) = exp (2πi t)` of `ℝ`.

* `γ(xy) = 1`. The hyperbolic plane `Q (x, y) = xy` becomes `(u² - v²) / 2` under the orthogonal
  change of variables `x = (u + v) / √2`, `y = (u - v) / √2`, so it has signature `(1, 1)` and
  `γ(xy) = exp (πi / 4) exp (-πi / 4) = 1`.
* `γ(x² + y²) = i`: signature `(2, 0)`.
-/

public section

open Complex Matrix
open scoped Real

namespace TauCeti.RealWeilIndexExamples

/-- The orthogonal reflection `(1 / √2) [[1, 1], [1, -1]]`, of determinant `-1`. -/
noncomputable def reflection : Matrix (Fin 2) (Fin 2) ℝ :=
  (√2)⁻¹ • !![1, 1; 1, -1]

/-- The scaling factor of `reflection`: `(1 / √2)² = 1 / 2`. -/
private theorem inv_sqrt_two_mul_inv_sqrt_two : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]

theorem reflection_mem_orthogonalGroup : reflection ∈ orthogonalGroup (Fin 2) ℝ := by
  refine (mem_orthogonalGroup_iff (Fin 2) ℝ).mpr ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_inv_sqrt_two] <;>
    norm_num

/-- In the reflected coordinates, `xy` is `(u² - v²) / 2`. -/
theorem proj_comp_reflection :
    (QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 2) 1).comp reflection.mulVecLin =
      QuadraticMap.weightedSumSquares ℝ ![(1 / 2 : ℝ), -(1 / 2)] := by
  ext x
  simp only [QuadraticMap.comp_apply, Matrix.mulVecLin_apply, QuadraticMap.proj_apply,
    QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, reflection, smul_mulVec,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one]
  linear_combination (x 0 ^ 2 - x 1 ^ 2) * inv_sqrt_two_mul_inv_sqrt_two

/-- **`γ(xy) = 1`** over `ℝ`: the hyperbolic plane has signature `(1, 1)`. -/
theorem weilIndex_proj_zero_one :
    Real.weilIndex (QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 2) 1) = 1 := by
  rw [← Real.weilIndex_comp_mulVecLin_of_mem_orthogonalGroup _ reflection_mem_orthogonalGroup,
    proj_comp_reflection, Real.weilIndex_weightedSumSquares fun i ↦ by fin_cases i <;> norm_num]
  simp [Fin.sum_univ_two, Real.sign_of_pos, Real.sign_of_neg]

/-- **`γ(x² + y²) = i`** over `ℝ`: signature `(2, 0)`. -/
theorem weilIndex_weightedSumSquares_one_one :
    Real.weilIndex (QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), 1]) = I := by
  rw [Real.weilIndex_weightedSumSquares fun i ↦ by fin_cases i <;> norm_num]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sign_one]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

end TauCeti.RealWeilIndexExamples
