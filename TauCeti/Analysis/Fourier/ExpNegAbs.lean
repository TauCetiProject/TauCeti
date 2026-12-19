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
* `TauCeti.integral_exp_mul_I_mul_sign_mul_exp_neg_mul_abs`,
  `TauCeti.fourier_sign_mul_exp_neg_mul_abs`: the same for the odd two-sided exponential, which is
  integrable by `TauCeti.integrable_sign_mul_exp_neg_mul_abs`.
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

/-- **The Lorentzian pairing of the two-sided exponential with a complex oscillation.** -/
theorem integral_exp_mul_I_mul_exp_neg_mul_abs (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ))
      = ((2 * a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have hint := integrable_exp_mul_I_mul_exp_neg_mul_abs ha b
  have hne₁ := Complex.ofReal_add_mul_I_ne_zero ha.ne' b
  have hne₂ := Complex.ofReal_sub_mul_I_ne_zero ha.ne' b
  -- The pairing is the sum `1 / (a + b i) + 1 / (a - b i)` of the two half-line pairings.
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
    setIntegral_Iic_exp_mul_I_mul_exp_neg_mul_abs ha,
    setIntegral_Ioi_exp_mul_I_mul_exp_neg_mul_abs ha, div_add_div _ _ hne₁ hne₂,
    Complex.ofReal_add_mul_I_mul_sub_mul_I, Complex.ofReal_div]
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
  have hne₁ := Complex.ofReal_add_mul_I_ne_zero ha.ne' b
  have hne₂ := Complex.ofReal_sub_mul_I_ne_zero ha.ne' b
  -- The signed half-line pairings are `-1 / (a + b i)` and `1 / (a - b i)`.
  have hIic : (∫ x in Iic (0 : ℝ), Complex.exp ((b : ℂ) * x * Complex.I) *
      ((Real.sign x * Real.exp (-(a * |x|)) : ℝ) : ℂ)) = -(1 / ((a : ℂ) + b * Complex.I)) := by
    rw [integral_Iic_eq_integral_Iio, setIntegral_congr_fun measurableSet_Iio hm, integral_neg,
      ← integral_Iic_eq_integral_Iio, setIntegral_Iic_exp_mul_I_mul_exp_neg_mul_abs ha]
  have hIoi : (∫ x in Ioi (0 : ℝ), Complex.exp ((b : ℂ) * x * Complex.I) *
      ((Real.sign x * Real.exp (-(a * |x|)) : ℝ) : ℂ)) = 1 / ((a : ℂ) - b * Complex.I) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hp,
      setIntegral_Ioi_exp_mul_I_mul_exp_neg_mul_abs ha]
  calc _ = -(1 / ((a : ℂ) + b * Complex.I)) + 1 / ((a : ℂ) - b * Complex.I) := by
        rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn, hIic,
          hIoi]
    _ = ((2 * b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I := by
        rw [neg_add_eq_sub, div_sub_div _ _ hne₂ hne₁,
          mul_comm ((a : ℂ) - b * Complex.I) (a + b * Complex.I),
          Complex.ofReal_add_mul_I_mul_sub_mul_I, Complex.ofReal_div]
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

/-- The inverse transform formula from B. Braams, `lean-DLMF`,
`DLMFMathlib/Analysis/Fourier/Sign.lean`, follows by reflecting the frequency. -/
theorem fourierInv_sign_mul_exp_neg_mul_abs (ha : 0 < a) (ξ : ℝ) :
    𝓕⁻ (fun x : ℝ ↦ (Real.sign x : ℂ) * (Real.exp (-(a * |x|)) : ℂ)) ξ =
      2 * Complex.I * (2 * π * ξ : ℝ) / ((a : ℂ) ^ 2 + ((2 * π * ξ : ℝ) : ℂ) ^ 2) := by
  simp_rw [← Complex.ofReal_mul, Real.fourierInv_eq_fourier_neg,
    fourier_sign_mul_exp_neg_mul_abs ha]
  push_cast
  ring

end TauCeti
