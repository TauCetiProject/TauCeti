/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ArithmeticFunction.SigmaCubic
/-! All coefficients and an explicit nonzero whole-error bound for normalized E₄. -/
public noncomputable section
namespace TauCeti
open _root_.ModularForm _root_.ModularFormClass _root_.EisensteinSeries

/-- All indices of the actual canonical form have an explicit cubic norm bound,
including its constant coefficient. -/
theorem eisensteinFourCoeff_norm_le (n : ℕ) :
    ‖(UpperHalfPlane.qExpansion 1 E₄).coeff n‖ ≤ 360 * (1 + (n : ℝ)) ^ 3 := by
  by_cases hn : n = 0
  · subst n
    rw [E₄, E_qExpansion_coeff_zero _ (show Even 4 from ⟨2, rfl⟩)]
    norm_num
  calc
    _ = 240 * (ArithmeticFunction.sigma 3 n : ℝ) := by
      rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hn]
      norm_num [norm_mul]
    _ ≤ 360 * (n : ℝ) ^ 3 := by nlinarith [sigma_three_le_three_halves_cube n]
    _ ≤ 360 * (1 + (n : ℝ)) ^ 3 := by
      gcongr
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The cubic main term has the explicit whole-error bound at all positive indices. -/
theorem eisensteinFourCoeff_error_le {n : ℕ} (hn : n ≠ 0) :
    ‖(UpperHalfPlane.qExpansion 1 E₄).coeff n - (240 * (n : ℝ) ^ 3 : ℝ)‖ ≤ 120 * (n : ℝ) ^ 3 := by
  have hlow := cube_le_sigma_three n
  have hhigh := sigma_three_le_three_halves_cube n
  rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hn]
  have heq : (240 : ℂ) * (ArithmeticFunction.sigma 3 n : ℂ) -
      ((240 * (n : ℝ) ^ 3 : ℝ) : ℂ) =
      ((240 * ((ArithmeticFunction.sigma 3 n : ℝ) - (n : ℝ) ^ 3) : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
  nlinarith

/-- The same effective bound dominates the whole error by its nonnegative main. -/
theorem eisensteinFourCoeff_error_dominated {n : ℕ} (hn : n ≠ 0) :
    ‖(UpperHalfPlane.qExpansion 1 E₄).coeff n - (240 * (n : ℝ) ^ 3 : ℝ)‖ ≤ 240 * (n : ℝ) ^ 3 := by
  exact (eisensteinFourCoeff_error_le hn).trans
    (by nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ _) 3])

/-- The whole-error term at index two is exactly 240 for the same canonical Eisenstein form. -/
theorem eisensteinFourCoeff_error_two :
    (UpperHalfPlane.qExpansion 1 E₄).coeff 2 - (240 * (2 : ℝ) ^ 3 : ℝ) = (240 : ℂ) := by
  rw [TauCeti.ModularForm.E₄_qExpansion_coeff_two]
  norm_num

end TauCeti
