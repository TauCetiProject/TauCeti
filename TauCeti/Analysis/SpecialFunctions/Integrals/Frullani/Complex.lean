/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ein

/-!
# Frullani's integral for complex rates

For `Re a > 0` and `Re b > 0` the Frullani integrand `s⁻¹ (e^{−as} − e^{−bs})` is integrable on
`(0, ∞)` and its integral is `log b − log a`, with the principal logarithm. This extends the real
case `Real.integral_Ioi_inv_mul_exp_neg_mul_sub`.

Split at `s = 1`, the integral is `Ein(b) − Ein(a) + E₁(a) − E₁(b)`, and
`Ein(z) − E₁(z) = log z + γ` (DLMF 6.2.4, `TauCeti.expIntegralE_one`).

## Main results

* `Complex.integrableOn_inv_mul_exp_neg_mul_sub`: integrability of the Frullani integrand.
* `Complex.integral_Ioi_inv_mul_exp_neg_mul_sub`: Frullani's integral
  `∫₀^∞ s⁻¹ (e^{−as} − e^{−bs}) ds = log b − log a`.

## References

* NIST *Digital Library of Mathematical Functions*, 6.2.4, <https://dlmf.nist.gov/6.2.E4>.
-/

public section

open MeasureTheory Set TauCeti

namespace Complex

/-- For `Re a > 0`, `s⁻¹ e^{−as}` is integrable on `(1, ∞)`. -/
private theorem integrableOn_inv_mul_exp_neg_mul_Ioi_one {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ)⁻¹ * exp (-(a * s))) (Ioi 1) := by
  have hexp : IntegrableOn (fun s : ℝ ↦ exp (-(a * s))) (Ioi 1) := by
    simpa only [neg_mul] using integrableOn_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 1
  refine Integrable.bdd_mul (c := 1) hexp.integrable
    (by fun_prop : Measurable fun s : ℝ ↦ (s : ℂ)⁻¹).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_inv, norm_real, Real.norm_of_nonneg (zero_le_one.trans hs.le)]
  exact inv_le_one_of_one_le₀ hs.le

/-- The Frullani integrand of the complex exponential is integrable on `(0, ∞)`: for `Re a > 0`
and `Re b > 0`, so is `s⁻¹ (e^{−as} − e^{−bs})`. -/
theorem integrableOn_inv_mul_exp_neg_mul_sub {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ)⁻¹ * (exp (-(a * s)) - exp (-(b * s)))) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h := (intervalIntegrable_one_sub_exp_neg_mul_div b).sub
      (intervalIntegrable_one_sub_exp_neg_mul_div a)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact h.congr_fun (fun s _ ↦ by ring) measurableSet_Ioc
  · simp_rw [mul_sub]
    exact (integrableOn_inv_mul_exp_neg_mul_Ioi_one ha).sub
      (integrableOn_inv_mul_exp_neg_mul_Ioi_one hb)

/-- **Frullani's integral** for the complex exponential: for `Re a > 0` and `Re b > 0`,
`∫₀^∞ s⁻¹ (e^{−as} − e^{−bs}) ds = log b − log a`, with the principal logarithm. This extends
`Real.integral_Ioi_inv_mul_exp_neg_mul_sub` to complex rates. -/
theorem integral_Ioi_inv_mul_exp_neg_mul_sub {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ)⁻¹ * (exp (-(a * s)) - exp (-(b * s))) = log b - log a := by
  have hI := integrableOn_inv_mul_exp_neg_mul_sub ha hb
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one] at hI ⊢
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hI.mono_set subset_union_left) (hI.mono_set subset_union_right)]
  -- on `(0, 1]` the integrand is the difference of the `Ein` integrands at `b` and at `a`
  have h₁ : ∫ s in Ioc (0 : ℝ) 1, (s : ℂ)⁻¹ * (exp (-(a * s)) - exp (-(b * s))) =
      expIntegralEin b - expIntegralEin a := by
    rw [← intervalIntegral.integral_of_le zero_le_one, expIntegralEin_def, expIntegralEin_def,
      ← intervalIntegral.integral_sub (intervalIntegrable_one_sub_exp_neg_mul_div b)
        (intervalIntegrable_one_sub_exp_neg_mul_div a)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  -- on `(1, ∞)` it is the difference of the `E₁` integrands at `a` and at `b`
  have hE (c : ℂ) (hc : 0 < c.re) : expIntegralE 1 c =
      ∫ s in Ioi (1 : ℝ), (s : ℂ)⁻¹ * exp (-(c * s)) := by
    rw [expIntegralE_eq_integral 1 hc]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [cpow_neg_one, mul_comm]
  have h₂ : ∫ s in Ioi (1 : ℝ), (s : ℂ)⁻¹ * (exp (-(a * s)) - exp (-(b * s))) =
      expIntegralE 1 a - expIntegralE 1 b := by
    simp_rw [mul_sub]
    rw [integral_sub (integrableOn_inv_mul_exp_neg_mul_Ioi_one ha)
      (integrableOn_inv_mul_exp_neg_mul_Ioi_one hb), hE a ha, hE b hb]
  rw [h₁, h₂, expIntegralE_one (Or.inl ha), expIntegralE_one (Or.inl hb)]
  ring

end Complex
