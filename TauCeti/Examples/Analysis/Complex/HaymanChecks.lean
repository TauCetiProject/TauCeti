/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Hayman.Admissible
import TauCeti.Analysis.Complex.Hayman.ExpPolynomial

/-!
# Regression examples: Hayman's theorem for exponentials of polynomials

For `G(z) = e^z` the saddle-point quantities are `a(r) = b(r) = r`. The exponential function is
Hayman-admissible, as the exponential of the polynomial `z`. The roots of the saddle-point equation
are `ζₙ = n`, and Hayman's theorem is Stirling's formula `1/n! ∼ eⁿ/(nⁿ √(2πn))`.

For `G(z) = e^{z + z²/2}`, the exponential generating function of the involutions, `a(r) = r + r²`
and `b(r) = r + 2r²`, and the coefficients satisfy
`aₙ ∼ e^{r + r²/2}/(rⁿ √(2π (r + 2r²)))` with `r > 0` the root of `r + r² = n`.
-/

public section

open Complex Filter Topology Asymptotics Polynomial
open scoped Real

namespace TauCeti.Examples.Hayman

/-- The polynomial `X` has nonnegative coefficients. -/
private theorem coeff_X_nonneg (j : ℕ) : 0 ≤ (X : ℝ[X]).coeff j := by
  rw [coeff_X]
  split_ifs <;> simp

/-- For `e^z`, `a(r) = r`. -/
private theorem haymanA_exp (r : ℝ) : haymanA exp r = r := by
  simpa using haymanA_exp_polynomial X r

/-- For `e^z`, `b(r) = r`. -/
private theorem haymanB_exp (r : ℝ) : haymanB exp r = r := by
  simpa using haymanB_exp_polynomial X r

/-- The exponential function is Hayman-admissible on the whole plane. -/
theorem isHaymanAdmissible_exp : IsHaymanAdmissible exp 0 ⊤ := by
  simpa using isHaymanAdmissible_exp_polynomial X (fun j _ ↦ coeff_X_nonneg j)
    fun d hd ↦ ⟨1, by simp, by simp; omega⟩

-- The saddle-point equation `a(r) = x` for `e^z` has the root `x`.
example (x : ℝ) : haymanA exp x = x := haymanA_exp x

-- Hayman's theorem for `e^z`, along `ζₙ = n`, is Stirling's formula for `1/n!`.
example : (fun n : ℕ ↦ ((n.factorial : ℂ))⁻¹) ~[atTop]
    fun n ↦ exp n / ((n : ℂ) ^ n * (√(2 * π * n) : ℂ)) := by
  have h := isHaymanAdmissible_exp.coeff_isEquivalent (a := fun n ↦ ((n.factorial : ℂ))⁻¹)
    (fun z _ ↦ by simpa [div_eq_inv_mul, exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z)
    (ζ := fun n ↦ (n : ℝ)) (by simpa using tendsto_natCast_atTop_atTop)
    (.of_forall fun n ↦ haymanA_exp n)
  simpa [haymanB_exp] using h

/-- For `P = z + z²/2`, `r P′(r) = r + r²`. -/
private theorem mul_eval_derivative_involutions (r : ℝ) :
    r * (X + C (1 / 2) * X ^ 2 : ℝ[X]).derivative.eval r = r + r ^ 2 := by
  simp
  ring

/-- For `P = z + z²/2`, `r P′(r) + r² P′′(r) = r + 2 r²`. -/
private theorem mul_eval_derivative_add_involutions (r : ℝ) :
    r * (X + C (1 / 2) * X ^ 2 : ℝ[X]).derivative.eval r +
      r ^ 2 * (X + C (1 / 2) * X ^ 2 : ℝ[X]).derivative.derivative.eval r = r + 2 * r ^ 2 := by
  simp
  ring

-- The coefficients of `e^{z + z²/2}`, which are the numbers of involutions divided by `n!`.
example {a : ℕ → ℝ} (ha : ∀ z : ℂ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (exp (z + z ^ 2 / 2)))
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n + r n ^ 2 = n) :
    a ~[atTop] fun n ↦ Real.exp (r n + r n ^ 2 / 2) /
      (r n ^ n * √(2 * π * (r n + 2 * r n ^ 2))) := by
  have h := coeff_exp_polynomial_isEquivalent (X + C (1 / 2) * X ^ 2)
    (fun j _ ↦ by
      rw [coeff_add, coeff_C_mul, coeff_X_pow]
      have := coeff_X_nonneg j
      positivity)
    (fun d hd ↦ ⟨1, by simp [coeff_X_pow], by simp; omega⟩)
    (a := a) (fun z ↦ by simpa [div_eq_inv_mul] using ha z)
    (r := r) (by simpa only [mul_eval_derivative_involutions] using hr)
  simp only [mul_eval_derivative_add_involutions] at h
  simpa [div_eq_inv_mul] using h

end TauCeti.Examples.Hayman
