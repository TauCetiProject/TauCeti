/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import TauCeti.NumberTheory.ArithmeticFunction.SigmaCubic
/-! All coefficients and an explicit nonzero whole-error bound for normalized E₄. -/
public noncomputable section
namespace TauCeti
open ModularForm ModularFormClass EisensteinSeries

/-- The coefficient of the actual normalized weight-four level-one Eisenstein form. -/
@[expose] def eisensteinFourCoeff (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (E (by norm_num : 3 ≤ 4))).coeff n

/-- The exact native coefficient formula holds at every index. -/
theorem eisensteinFourCoeff_eq (n : ℕ) :
    eisensteinFourCoeff n = if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℂ) := by
  unfold eisensteinFourCoeff
  rw [E_qExpansion_coeff (by norm_num : 3 ≤ 4) (by decide : Even 4)]
  norm_num [bernoulli]

/-- Every coefficient of the actual Eisenstein form is a natural number. -/
theorem eisensteinFourCoeff_exists_nat (n : ℕ) : ∃ a : ℕ, eisensteinFourCoeff n = (a : ℂ) := by
  rw [eisensteinFourCoeff_eq]
  by_cases hn : n = 0
  · exact ⟨1, by simp [hn]⟩
  · exact ⟨240 * ArithmeticFunction.sigma 3 n, by simp [hn]⟩

/-- Every coefficient of the actual Eisenstein form is an integer. -/
theorem eisensteinFourCoeff_exists_int (n : ℕ) : ∃ a : ℤ, eisensteinFourCoeff n = (a : ℂ) := by
  obtain ⟨a, ha⟩ := eisensteinFourCoeff_exists_nat n
  exact ⟨(a : ℤ), by simpa using ha⟩

/-- The cubic main term has the explicit whole-error bound at all positive indices. -/
theorem eisensteinFourCoeff_error_le {n : ℕ} (hn : n ≠ 0) :
    ‖eisensteinFourCoeff n - (240 * (n : ℝ) ^ 3 : ℝ)‖ ≤ 120 * (n : ℝ) ^ 3 := by
  have hlow := cube_le_sigma_three hn
  have hhigh := sigma_three_le_three_halves_cube n
  rw [eisensteinFourCoeff_eq, ite_eq_right hn]
  have heq : (240 : ℂ) * (ArithmeticFunction.sigma 3 n : ℂ) -
      ((240 * (n : ℝ) ^ 3 : ℝ) : ℂ) =
      ((240 * ((ArithmeticFunction.sigma 3 n : ℝ) - (n : ℝ) ^ 3) : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
  nlinarith

/-- The same effective bound dominates the whole error by its nonnegative main. -/
theorem eisensteinFourCoeff_error_dominated {n : ℕ} (hn : n ≠ 0) :
    ‖eisensteinFourCoeff n - (240 * (n : ℝ) ^ 3 : ℝ)‖ ≤ 240 * (n : ℝ) ^ 3 := by
  exact (eisensteinFourCoeff_error_le hn).trans
    (by nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ _) 3])

/-- The whole-error term is genuinely nonzero: its value at index two is exactly 240. -/
theorem eisensteinFourCoeff_error_two :
    eisensteinFourCoeff 2 - (240 * (2 : ℝ) ^ 3 : ℝ) = (240 : ℂ) := by
  rw [eisensteinFourCoeff_eq]
  have hs : ArithmeticFunction.sigma 3 2 = 9 := by
    have h := ArithmeticFunction.sigma_apply_prime_pow (k := 3) (i := 1) (by norm_num : Nat.Prime 2)
    norm_num [Finset.sum_range_succ] at h
    exact h
  norm_num [hs]

end TauCeti
