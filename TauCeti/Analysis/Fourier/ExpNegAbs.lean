/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Analysis.Complex.Coordinates
import TauCeti.Analysis.Fourier.Continuous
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

## Main results

* `TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs`: the Lorentzian pairing;
* `TauCeti.fourier_exp_neg_mul_abs`: the Fourier transform itself;
* `TauCeti.fourier_exp_neg_mul_abs_div` and `TauCeti.fourier_const_mul_exp_neg_mul_abs`: the
  transforms of the resolvent and unit-mass normalizations.
-/

public section

open MeasureTheory Set
open scoped FourierTransform Real

namespace TauCeti

variable {a : ℝ}

/-- **The Lorentzian pairing of the two-sided exponential with a complex oscillation.** -/
theorem integral_exp_mul_I_mul_exp_neg_mul_abs (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ))
      = ((2 * a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  -- Rewrite the integrand as a single complex exponential on each half-line.
  have hre₁ : ((a : ℂ) + b * Complex.I).re = a := by simp
  have hre₂ : (-(a : ℂ) + b * Complex.I).re = -a := by simp
  have hm : EqOn (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ))
      (fun x : ℝ ↦ Complex.exp (((a : ℂ) + b * Complex.I) * x)) (Iic 0) := by
    intro x hx
    have hxa : -(a * |x|) = a * x := by rw [abs_of_nonpos (mem_Iic.mp hx)]; ring
    simpa only [hxa] using exp_mul_I_mul_ofReal_exp_mul b a x
  have hp : EqOn (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ))
      (fun x : ℝ ↦ Complex.exp ((-(a : ℂ) + b * Complex.I) * x)) (Ioi 0) := by
    intro x hx
    have hxa : -(a * |x|) = -a * x := by rw [abs_of_pos (mem_Ioi.mp hx)]; ring
    simpa only [hxa, Complex.ofReal_neg] using exp_mul_I_mul_ofReal_exp_mul b (-a) x
  have hint := integrable_exp_mul_I_mul_exp_neg_mul_abs ha b
  have hne₁ := Complex.ofReal_add_mul_I_ne_zero ha.ne' b
  have hne₂ : -(a : ℂ) + b * Complex.I ≠ 0 := by
    simpa using Complex.ofReal_add_mul_I_ne_zero (neg_ne_zero.2 ha.ne') b
  have hsq : (0 : ℝ) < a ^ 2 + b ^ 2 := by positivity
  -- Evaluate the two half-line integrals and combine the resulting rational functions.
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
    setIntegral_congr_fun measurableSet_Iic hm, setIntegral_congr_fun measurableSet_Ioi hp,
    integral_exp_mul_complex_Iic (by rw [hre₁]; exact ha),
    integral_exp_mul_complex_Ioi (by rw [hre₂]; linarith)]
  have hprod : ((a : ℂ) + b * Complex.I) * (-(a : ℂ) + b * Complex.I)
      = -((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
    linear_combination ((b : ℂ) ^ 2) * Complex.I_sq
  have hdenom : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
    push_cast at this
    exact this
  rw [Complex.ofReal_div]
  push_cast
  simp only [mul_zero, Complex.exp_zero]
  field_simp
  linear_combination (-2 * (a : ℂ)) * hprod

/-- **The Fourier transform of the two-sided exponential.** With Mathlib's normalisation
`𝓕 f ξ = ∫ x, exp (-2 π i x ξ) f x`, the transform of `x ↦ exp (-(a * |x|))` is the Lorentzian
`2 * a / (a ^ 2 + (2 * π * ξ) ^ 2)`. -/
theorem fourier_exp_neg_mul_abs (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (Real.exp (-(a * |x|)) : ℂ)) ξ
      = ((2 * a / (a ^ 2 + (2 * π * ξ) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  -- Unfold the real inner product and scalar action to match the oscillatory-integral lemma.
  calc
    _ = ∫ x : ℝ, Complex.exp (((-(2 * π * ξ) : ℝ) : ℂ) * x * Complex.I) *
        (Real.exp (-(a * |x|)) : ℂ) := integral_congr_ae (.of_forall fun x ↦ by
      change Complex.exp ((↑(-2 * π * (inner ℝ x ξ : ℝ)) * Complex.I)) •
        (Real.exp (-(a * |x|)) : ℂ) = _
      rw [smul_eq_mul]
      congr 2
      push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      ring)
    _ = _ := by
      rw [integral_exp_mul_I_mul_exp_neg_mul_abs ha]
      norm_num

/-- The Fourier multiplier of the normalized kernel of `a² - D²`. -/
theorem fourier_exp_neg_mul_abs_div {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (↑(Real.exp (-a * |x|) / (2 * a)) : ℂ)) ξ =
      (((a ^ 2 + (2 * π * ξ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hk :
      (fun x : ℝ ↦ (↑(Real.exp (-a * |x|) / (2 * a)) : ℂ)) =
        (↑((2 * a)⁻¹) : ℂ) • (fun x : ℝ ↦ (↑(Real.exp (-(a * |x|))) : ℂ)) := by
    funext x
    simp only [neg_mul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, Complex.ofReal_mul]
  rw [hk, Real.fourier_const_smul, Pi.smul_apply, fourier_exp_neg_mul_abs ha, smul_eq_mul,
    ← Complex.ofReal_mul]
  congr 1
  field_simp [ha.ne']

/-- The unit-mass exponential kernel supplies one reciprocal quadratic factor. -/
theorem fourier_const_mul_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (↑(a / 2 * Real.exp (-a * |x|)) : ℂ)) ξ =
      (((1 + (2 * π * ξ / a) ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hk :
      (fun x : ℝ ↦ (↑(a / 2 * Real.exp (-a * |x|)) : ℂ)) =
        (↑(a ^ 2) : ℂ) • (fun x : ℝ ↦ (↑(Real.exp (-a * |x|) / (2 * a)) : ℂ)) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [hk, Real.fourier_const_smul, Pi.smul_apply, fourier_exp_neg_mul_abs_div ha, smul_eq_mul,
    ← Complex.ofReal_mul]
  congr 1
  field_simp [ha.ne']

end TauCeti
