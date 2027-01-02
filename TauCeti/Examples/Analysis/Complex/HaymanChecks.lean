/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Hayman.ExpPolynomial
public import TauCeti.Analysis.Complex.Hayman.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regression example: Hayman's theorem for the exponential function

For `G(z) = e^z` the saddle-point quantities are `a(r) = b(r) = r`. The exponential function is
Hayman-admissible as the exponential of the polynomial `P = X`
(`TauCeti.isHaymanAdmissible_exp_polynomial`). The roots of the saddle-point equation are
`ζₙ = n`, and Hayman's theorem is Stirling's formula `1/n! ∼ eⁿ/(nⁿ √(2πn))`. The product
`e^z e^z = e^{2z}` is admissible as a product of admissible functions, with `a(r) = b(r) = 2r`;
the roots are `ζₙ = n/2`, and Hayman's theorem for it is Stirling's formula for `2ⁿ/n!`.

The exponential generating function `e^{z + z²/2}` of involutions is admissible as the exponential
of a polynomial with nonnegative coefficients and `1` in its support, with `a(r) = r + r²` and
`b(r) = r + 2r²`, so the Moser–Wyman formula `TauCeti.coeff_exp_polynomial_isEquivalent` applies
to it.
-/

public section

open Complex Filter Topology Asymptotics
open scoped Real

namespace TauCeti.Examples.Hayman

/-- For `e^z`, `a(r) = r`. -/
private theorem haymanA_exp : haymanA exp = fun r ↦ r := by
  funext r
  simp [haymanA_def, Complex.deriv_exp, exp_ne_zero]

/-- For `e^z`, `b(r) = r`. -/
private theorem haymanB_exp (r : ℝ) : haymanB exp r = r := by
  simp [haymanB_def, haymanA_exp]

/-- The exponential function is Hayman-admissible on the whole plane: it is `e^{P}` for `P = X`. -/
theorem isHaymanAdmissible_exp : IsHaymanAdmissible exp 0 ⊤ := by
  have h := isHaymanAdmissible_exp_polynomial Polynomial.X (fun n ↦ ?_) fun d hd ↦ ⟨1, by simp, ?_⟩
  · simpa using h
  · rw [Polynomial.coeff_X]
    split_ifs <;> norm_num
  · exact fun h ↦ by have := Nat.le_of_dvd one_pos h; omega

-- The saddle-point equation `a(r) = x` for `e^z` has the root `x`.
example (x : ℝ) : haymanA exp x = x := by rw [haymanA_exp]

-- Hayman's theorem for `e^z`, along `ζₙ = n`, is Stirling's formula for `1/n!`.
example : (fun n : ℕ ↦ ((n.factorial : ℂ))⁻¹) ~[atTop]
    fun n ↦ exp n / ((n : ℂ) ^ n * (√(2 * π * n) : ℂ)) := by
  have h := isHaymanAdmissible_exp.coeff_isEquivalent (a := fun n ↦ ((n.factorial : ℂ))⁻¹)
    (fun z _ ↦ by simpa [div_eq_inv_mul, exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z)
    (ζ := fun n ↦ (n : ℝ)) (by simpa using tendsto_natCast_atTop_atTop)
    (.of_forall fun n ↦ by rw [haymanA_exp])
  simpa [haymanB_exp] using h

/-- The product `e^z e^z = e^{2z}` is admissible, as a product of admissible functions. -/
private theorem isHaymanAdmissible_exp_mul_exp : IsHaymanAdmissible (fun z ↦ exp z * exp z) 0 ⊤ :=
  max_self (0 : ℝ) ▸ isHaymanAdmissible_exp.mul isHaymanAdmissible_exp

/-- For `e^z e^z`, `a(r) = 2r`. -/
private theorem haymanA_exp_mul_exp (r : ℝ) : haymanA (fun z ↦ exp z * exp z) r = 2 * r := by
  rw [haymanA_mul differentiableAt_exp differentiableAt_exp (exp_ne_zero _) (exp_ne_zero _),
    haymanA_exp]
  ring

/-- For `e^z e^z`, `b(r) = 2r`. -/
private theorem haymanB_exp_mul_exp (r : ℝ) : haymanB (fun z ↦ exp z * exp z) r = 2 * r := by
  rw [haymanB_mul analyticAt_cexp analyticAt_cexp (exp_ne_zero _) (exp_ne_zero _),
    haymanB_exp]
  ring

-- Hayman's theorem for the product `e^z e^z`, along `ζₙ = n/2`, is Stirling's formula for
-- `[zⁿ] e^{2z} = 2ⁿ/n!`.
example : (fun n : ℕ ↦ (2 : ℂ) ^ n / n.factorial) ~[atTop]
    fun n ↦ exp n / (((n / 2 : ℝ) : ℂ) ^ n * (√(2 * π * n) : ℂ)) := by
  have h := isHaymanAdmissible_exp_mul_exp.coeff_isEquivalent
    (a := fun n ↦ (2 : ℂ) ^ n / n.factorial)
    (fun z _ ↦ by
      rw [← Complex.exp_add, ← two_mul]
      simpa [div_eq_inv_mul, exp_eq_exp_ℂ, mul_pow, mul_assoc, mul_comm, mul_left_comm] using
        NormedSpace.expSeries_div_hasSum_exp (2 * z))
    (ζ := fun n ↦ (n / 2 : ℝ))
    (by simpa using tendsto_natCast_atTop_atTop.atTop_div_const (zero_lt_two' ℝ))
    (.of_forall fun n ↦ by rw [haymanA_exp_mul_exp]; ring)
  refine h.congr_right (.of_forall fun n ↦ ?_)
  dsimp only
  rw [haymanB_exp_mul_exp, ← Complex.exp_add]
  congr 4 <;> push_cast <;> ring

-- The exponential generating function `e^{z + z²/2}` of involutions is admissible.
example : IsHaymanAdmissible
    (fun z ↦ exp (Polynomial.aeval z (Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2)))
    0 ⊤ := by
  refine isHaymanAdmissible_exp_polynomial _ (fun n ↦ ?_) fun d hd ↦ ⟨1, by simp, ?_⟩
  · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> norm_num
  · exact fun h ↦ by have := Nat.le_of_dvd one_pos h; omega

-- For `e^{z + z²/2}`, `a(r) = r + r²` and `b(r) = r + 2r²`.
example (r : ℝ) : haymanA
    (fun z ↦ exp (Polynomial.aeval z (Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2)))
    r = r + r ^ 2 := by
  simp only [haymanA_exp_aeval, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C_mul_X_pow, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_pow]
  ring

example (r : ℝ) : haymanB
    (fun z ↦ exp (Polynomial.aeval z (Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2)))
    r = r + 2 * r ^ 2 := by
  simp only [haymanB_exp_aeval, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_one, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_pow]
  ring

end TauCeti.Examples.Hayman
