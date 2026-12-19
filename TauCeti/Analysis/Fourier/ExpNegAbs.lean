/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Basic.Real.Sign
public import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Analysis.Complex.Coordinates
import TauCeti.Analysis.SpecialFunctions.Exp.Oscillation
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.Sign

/-!
# The Fourier transform of the two-sided exponential

For `0 < a` the function `x ↦ exp (-(a * |x|))` on `ℝ` is integrable, and pairing it against the
oscillation `exp (b * x * I)` produces the Lorentzian `2 * a / (a ^ 2 + b ^ 2)`. In Mathlib's
normalisation `𝓕 f ξ = ∫ x, exp (-2 π i x ξ) f x` this reads

`𝓕 (fun x ↦ exp (-(a * |x|))) ξ = 2 * a / (a ^ 2 + (2 * π * ξ) ^ 2)`.

The proof splits the line at the origin, where `|x|` becomes `∓x`, and evaluates the two
resulting complex exponential integrals with `integral_exp_mul_complex_Iic` and
`integral_exp_mul_complex_Ioi`.

The same splitting computes the transform of the odd two-sided exponential
`x ↦ sign x * exp (-(a * |x|))`, the derivative of `-exp (-(a * |x|)) / a` off the origin:

`𝓕 (fun x ↦ sign x * exp (-(a * |x|))) ξ = -(4 * π * ξ / (a ^ 2 + (2 * π * ξ) ^ 2)) * I`.

## Main results

* `TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs`: the Lorentzian pairing;
* `TauCeti.fourier_exp_neg_mul_abs`: the Fourier transform itself;
* `TauCeti.integrable_sign_mul_exp_neg_mul_abs`,
  `TauCeti.integral_exp_mul_I_mul_sign_mul_exp_neg_mul_abs`,
  `TauCeti.fourier_sign_mul_exp_neg_mul_abs`: the same for the odd two-sided exponential.
-/

public section

open MeasureTheory Set
open scoped FourierTransform Real

namespace TauCeti

variable {a : ℝ}

/-- Mathlib's Fourier phase `-2πxξ` on the line is the oscillation `b * x` with `b = -2πξ`. -/
private theorem fourier_phase_eq (ξ x : ℝ) :
    ((-2 * π * x * ξ : ℝ) : ℂ) = ((-(2 * π * ξ) : ℝ) : ℂ) * x := by
  push_cast
  ring

/-- On the left half-line, the pairing of `exp (-(a * |x|))` with `exp (b * x * I)` is
`1 / (a + b i)`. -/
private theorem setIntegral_Iic_exp_mul_I_mul_exp_neg_mul_abs (ha : 0 < a) (b : ℝ) :
    (∫ x in Iic (0 : ℝ), Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ))
      = 1 / ((a : ℂ) + b * Complex.I) := by
  -- There `|x| = -x`, so the integrand is the single complex exponential `exp ((a + b i) x)`.
  have hm : EqOn
      (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ))
      (fun x : ℝ ↦ Complex.exp (((a : ℂ) + b * Complex.I) * x)) (Iic 0) := by
    intro x hx
    have hxa : -(a * |x|) = a * x := by rw [abs_of_nonpos (mem_Iic.mp hx)]; ring
    simpa only [hxa] using exp_mul_I_mul_ofReal_exp_mul b a x
  rw [setIntegral_congr_fun measurableSet_Iic hm,
    integral_exp_mul_complex_Iic (by simpa using ha)]
  simp

/-- On the right half-line, the pairing of `exp (-(a * |x|))` with `exp (b * x * I)` is
`1 / (a - b i)`. -/
private theorem setIntegral_Ioi_exp_mul_I_mul_exp_neg_mul_abs (ha : 0 < a) (b : ℝ) :
    (∫ x in Ioi (0 : ℝ), Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ))
      = 1 / ((a : ℂ) - b * Complex.I) := by
  -- There `|x| = x`, so the integrand is the single complex exponential `exp ((-a + b i) x)`.
  have hp : EqOn
      (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ))
      (fun x : ℝ ↦ Complex.exp ((-(a : ℂ) + b * Complex.I) * x)) (Ioi 0) := by
    intro x hx
    have hxa : -(a * |x|) = -a * x := by rw [abs_of_pos (mem_Ioi.mp hx)]; ring
    simpa only [hxa, Complex.ofReal_neg] using exp_mul_I_mul_ofReal_exp_mul b (-a) x
  rw [setIntegral_congr_fun measurableSet_Ioi hp,
    integral_exp_mul_complex_Ioi (by simpa using ha)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div, ← div_neg, neg_add', neg_neg]

/-- The common denominator of the two half-line pairings:
`(a + b i) (a - b i) = a ^ 2 + b ^ 2`. -/
private theorem add_mul_I_mul_sub_mul_I (a b : ℝ) :
    ((a : ℂ) + b * Complex.I) * ((a : ℂ) - b * Complex.I) = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
  push_cast
  linear_combination (-(b : ℂ) ^ 2) * Complex.I_sq

/-- **The Lorentzian pairing of the two-sided exponential with a complex oscillation.** -/
theorem integral_exp_mul_I_mul_exp_neg_mul_abs (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ))
      = ((2 * a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have hint := integrable_exp_mul_I_mul_exp_neg_mul_abs ha b
  have hprod := add_mul_I_mul_sub_mul_I a b
  have hne : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hne₁ : (a : ℂ) + b * Complex.I ≠ 0 := left_ne_zero_of_mul (hprod ▸ hne)
  have hne₂ : (a : ℂ) - b * Complex.I ≠ 0 := right_ne_zero_of_mul (hprod ▸ hne)
  -- The pairing is the sum `1 / (a + b i) + 1 / (a - b i)` of the two half-line pairings.
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
    setIntegral_Iic_exp_mul_I_mul_exp_neg_mul_abs ha,
    setIntegral_Ioi_exp_mul_I_mul_exp_neg_mul_abs ha, div_add_div _ _ hne₁ hne₂, hprod,
    Complex.ofReal_div]
  push_cast
  ring

/-- **The Fourier transform of the two-sided exponential.** With Mathlib's normalisation
`𝓕 f ξ = ∫ x, exp (-2 π i x ξ) f x`, the transform of `x ↦ exp (-(a * |x|))` is the Lorentzian
`2 * a / (a ^ 2 + (2 * π * ξ) ^ 2)`. -/
theorem fourier_exp_neg_mul_abs (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (Real.exp (-(a * |x|)) : ℂ)) ξ
      = ((2 * a / (a ^ 2 + (2 * π * ξ) ^ 2) : ℝ) : ℂ) := by
  -- Write Mathlib's phase `-2πxξ` as `b * x` with `b = -2πξ`, the oscillatory-integral form.
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, fourier_phase_eq ξ,
    integral_exp_mul_I_mul_exp_neg_mul_abs ha]
  norm_num

/-- The odd two-sided exponential `x ↦ sign x * exp (-(a * |x|))` is integrable for `0 < a`. -/
theorem integrable_sign_mul_exp_neg_mul_abs (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.sign x * Real.exp (-(a * |x|))) := by
  refine (integrable_exp_neg_mul_abs ha).mono'
    (measurable_real_sign.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sign_le_one x)

/-- **The pairing of the odd two-sided exponential with a complex oscillation.** -/
theorem integral_exp_mul_I_mul_sign_mul_exp_neg_mul_abs (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, Complex.exp ((b : ℂ) * x * Complex.I) *
        ((Real.sign x * Real.exp (-(a * |x|)) : ℝ) : ℂ))
      = ((2 * b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I := by
  -- Off the origin, `sign x` is `-1` on the left half-line and `1` on the right one.
  have hm : EqOn (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) *
        ((Real.sign x * Real.exp (-(a * |x|)) : ℝ) : ℂ))
      (fun x : ℝ ↦ -(Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ)))
      (Iio 0) := by
    intro x hx
    simp [Real.sign_of_neg (mem_Iio.mp hx)]
  have hp : EqOn (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) *
        ((Real.sign x * Real.exp (-(a * |x|)) : ℝ) : ℂ))
      (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ))
      (Ioi 0) := by
    intro x hx
    simp [Real.sign_of_pos (mem_Ioi.mp hx)]
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) *
      ((Real.sign x * Real.exp (-(a * |x|)) : ℝ) : ℂ)) :=
    (integrable_sign_mul_exp_neg_mul_abs ha).ofReal.bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun x ↦ by simp [Complex.norm_exp])
  have hprod := add_mul_I_mul_sub_mul_I a b
  have hne : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hne₁ : (a : ℂ) + b * Complex.I ≠ 0 := left_ne_zero_of_mul (hprod ▸ hne)
  have hne₂ : (a : ℂ) - b * Complex.I ≠ 0 := right_ne_zero_of_mul (hprod ▸ hne)
  -- The pairing is the difference `1 / (a - b i) - 1 / (a + b i)` of the two half-line pairings.
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
    integral_Iic_eq_integral_Iio, setIntegral_congr_fun measurableSet_Iio hm,
    setIntegral_congr_fun measurableSet_Ioi hp, integral_neg, ← integral_Iic_eq_integral_Iio,
    setIntegral_Iic_exp_mul_I_mul_exp_neg_mul_abs ha,
    setIntegral_Ioi_exp_mul_I_mul_exp_neg_mul_abs ha, neg_add_eq_sub, div_sub_div _ _ hne₂ hne₁,
    mul_comm ((a : ℂ) - b * Complex.I) (a + b * Complex.I), hprod, Complex.ofReal_div]
  push_cast
  ring

/-- **The Fourier transform of the odd two-sided exponential.** With Mathlib's normalisation
`𝓕 f ξ = ∫ x, exp (-2 π i x ξ) f x`, the transform of `x ↦ sign x * exp (-(a * |x|))` is
`-(4 π ξ / (a ^ 2 + (2 π ξ) ^ 2)) i`. -/
theorem fourier_sign_mul_exp_neg_mul_abs (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ((Real.sign x * Real.exp (-(a * |x|)) : ℝ) : ℂ)) ξ
      = -((4 * π * ξ / (a ^ 2 + (2 * π * ξ) ^ 2) : ℝ) : ℂ) * Complex.I := by
  -- Write Mathlib's phase `-2πxξ` as `b * x` with `b = -2πξ`, the oscillatory-integral form.
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, fourier_phase_eq ξ,
    integral_exp_mul_I_mul_sign_mul_exp_neg_mul_abs ha]
  push_cast
  ring

end TauCeti
