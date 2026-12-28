/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Frullani's integral for the exponential

For `a, b > 0`, the integrand `s⁻¹ (exp (-a s) - exp (-b s))` is integrable on `(0, ∞)`, being
bounded by `|b - a| exp (-min a b · s)`, and Mathlib's `Frullani.integral_Ioi_eq` evaluates its
integral as `log (b / a)`. The integrand has constant sign, so its absolute integral is
`|log (b / a)|`.

## Main results

* `Real.integrableOn_inv_mul_exp_neg_mul_sub`: integrability of the Frullani integrand.
* `Real.integral_Ioi_inv_mul_exp_neg_mul_sub`: Frullani's integral
  `∫₀^∞ s⁻¹ (exp (-a s) - exp (-b s)) ds = log (b / a)`.
* `Real.integral_Ioi_abs_inv_mul_exp_neg_mul_sub`: the absolute integral is `|log (b / a)|`.
-/

public section

open Filter MeasureTheory Set

namespace Real

/-- The Frullani integrand of the exponential is integrable on `(0, ∞)`: it is bounded by
`|b - a| exp (-min a b · s)`. -/
theorem integrableOn_inv_mul_exp_neg_mul_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s ↦ s⁻¹ * (exp (-(a * s)) - exp (-(b * s)))) (Ioi 0) := by
  wlog hab : a ≤ b generalizing a b
  · exact ((this hb ha (le_of_not_ge hab)).neg).congr_fun
      (fun s _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 ha).const_mul (b - a)) ?_ ?_
  · exact (ContinuousOn.mul (continuousOn_inv₀.mono fun s hs ↦ ne_of_gt hs)
      (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
    have hs : 0 < s := hs
    have h₁ : exp (-(b * s)) ≤ exp (-(a * s)) := exp_le_exp.2 (by nlinarith)
    have he : exp (-(b * s)) = exp (-(a * s)) * exp (-((b - a) * s)) := by
      rw [← exp_add]; ring_nf
    have h₂ : exp (-(a * s)) - exp (-(b * s)) ≤ s * ((b - a) * exp (-a * s)) := by
      have := add_one_le_exp (-((b - a) * s))
      rw [he, neg_mul]
      nlinarith [exp_pos (-(a * s))]
    rw [norm_mul, norm_inv, norm_of_nonneg hs.le, norm_of_nonneg (sub_nonneg.2 h₁),
      inv_mul_le_iff₀ hs]
    exact h₂

/-- **Frullani's integral** for the exponential:
`∫₀^∞ s⁻¹ (exp (-a s) - exp (-b s)) ds = log (b / a)` for `a, b > 0`. -/
theorem integral_Ioi_inv_mul_exp_neg_mul_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in Ioi 0, s⁻¹ * (exp (-(a * s)) - exp (-(b * s))) = log (b / a) := by
  have hc : Continuous fun x : ℝ ↦ exp (-x) := by fun_prop
  have h := Frullani.integral_Ioi_eq (f := fun x : ℝ ↦ exp (-x)) (L := 1) (R := 0)
    (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi) ha hb
    ((hc.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds) tendsto_exp_neg_atTop_nhds_zero
    (by simpa only [smul_eq_mul] using integrableOn_inv_mul_exp_neg_mul_sub ha hb)
  simpa only [smul_eq_mul, sub_zero, mul_one] using h

/-- The Frullani integrand of the exponential has constant sign, so its absolute integral is the
absolute value `|log (b / a)|` of its integral. -/
theorem integral_Ioi_abs_inv_mul_exp_neg_mul_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in Ioi 0, |s⁻¹ * (exp (-(a * s)) - exp (-(b * s)))| = |log (b / a)| := by
  rcases le_total a b with hab | hab
  · have hlog : 0 ≤ log (b / a) := log_nonneg ((one_le_div ha).2 hab)
    rw [abs_of_nonneg hlog, ← integral_Ioi_inv_mul_exp_neg_mul_sub ha hb]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ abs_of_nonneg ?_
    have hs : 0 < s := hs
    exact mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 (exp_le_exp.2 (by nlinarith)))
  · have hlog : log (b / a) ≤ 0 := log_nonpos (div_nonneg hb.le ha.le) ((div_le_one ha).2 hab)
    rw [abs_of_nonpos hlog, ← integral_Ioi_inv_mul_exp_neg_mul_sub ha hb, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ abs_of_nonpos ?_
    have hs : 0 < s := hs
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs.le)
      (sub_nonpos.2 (exp_le_exp.2 (by nlinarith)))

end Real
