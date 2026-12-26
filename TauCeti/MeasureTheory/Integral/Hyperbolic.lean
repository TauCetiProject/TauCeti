/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tails of the reciprocal hyperbolic sine and cosine

The primitives of the hyperbolic cosecant and secant give exact tail integrals.
These turn the archimedean terms in discriminant estimates with compactly supported
test functions into integrals over bounded intervals.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

/-- A primitive of the hyperbolic cosecant away from zero. -/
theorem hasDerivAt_log_tanh_div_two {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ log (tanh (t / 2))) (1 / sinh x) x := by
  have hsinh := sinh_ne_zero.mpr (div_ne_zero hx two_ne_zero)
  have ht : tanh (x / 2) ≠ 0 := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_ne_zero hsinh (cosh_pos _).ne'
  refine (((hasDerivAt_tanh (x / 2)).comp (h₂ := Real.tanh) x
    ((hasDerivAt_id' x).div_const 2)).log ht).congr_deriv ?_
  have hs : sinh x = 2 * sinh (x / 2) * cosh (x / 2) := by
    rw [← sinh_two_mul, mul_div_cancel₀ _ two_ne_zero]
  simp only [Function.comp_apply, tanh_eq_sinh_div_cosh, hs]
  field_simp [hsinh]

/-- The logarithmic primitive of the hyperbolic cosecant vanishes at infinity. -/
theorem tendsto_log_tanh_div_two_atTop :
    Tendsto (fun x : ℝ ↦ log (tanh (x / 2))) atTop (𝓝 0) := by
  simpa using (tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const two_pos)).log
    (by norm_num : (1 : ℝ) ≠ 0)

/-- The hyperbolic cosecant is integrable above any positive cutoff. -/
theorem integrableOn_Ioi_one_div_sinh {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x ↦ 1 / sinh x) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hx ↦ hasDerivAt_log_tanh_div_two (ha.trans_le hx).ne')
    (fun _ hx ↦ one_div_nonneg.mpr (sinh_pos_iff.mpr (ha.trans hx)).le)
    tendsto_log_tanh_div_two_atTop

/-- The tail of the hyperbolic cosecant above a positive cutoff. -/
theorem integral_Ioi_one_div_sinh {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi a, 1 / sinh x = -log (tanh (a / 2)) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hx ↦ hasDerivAt_log_tanh_div_two (ha.trans_le hx).ne')
    (integrableOn_Ioi_one_div_sinh ha) tendsto_log_tanh_div_two_atTop, zero_sub]

/-- A primitive of the hyperbolic secant. -/
theorem hasDerivAt_two_mul_arctan_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * arctan (exp t)) (1 / cosh x) x := by
  refine ((hasDerivAt_exp x).arctan.const_mul 2).congr_deriv ?_
  rw [cosh_eq, exp_neg]
  field_simp
  ring

/-- The primitive of the hyperbolic secant tends to π at infinity. -/
theorem tendsto_two_mul_arctan_exp_atTop :
    Tendsto (fun x : ℝ ↦ 2 * arctan (exp x)) atTop (𝓝 π) := by
  simpa only [Function.comp_apply, mul_div_cancel₀ π two_ne_zero] using
    ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_exp_atTop).const_mul 2

/-- The hyperbolic secant is integrable on every right half-line. -/
theorem integrableOn_Ioi_one_div_cosh (a : ℝ) :
    IntegrableOn (fun x ↦ 1 / cosh x) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_two_mul_arctan_exp x)
    (fun x _ ↦ one_div_nonneg.mpr (cosh_pos x).le) tendsto_two_mul_arctan_exp_atTop

/-- The tail of the hyperbolic secant. -/
theorem integral_Ioi_one_div_cosh (a : ℝ) :
    ∫ x in Ioi a, 1 / cosh x = π - 2 * arctan (exp a) :=
  integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_two_mul_arctan_exp x)
    (integrableOn_Ioi_one_div_cosh a) tendsto_two_mul_arctan_exp_atTop

/-- The contribution of the hyperbolic weight alone to the first archimedean
integral. The numerator cancels the singularity of the hyperbolic cosecant. -/
theorem integral_Ioi_one_sub_inv_cosh_div_sinh :
    (∫ x in Ioi (0 : ℝ), (1 - (cosh x)⁻¹) / sinh x) = log 2 := by
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun t ↦ -log (1 + (cosh t)⁻¹)) ((1 - (cosh x)⁻¹) / sinh x) x := by
    have hc : 0 < 1 + (cosh x)⁻¹ := by positivity
    refine (((hasDerivAt_inv_cosh x).const_add 1).log hc.ne').neg.congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    field_simp [(sinh_pos_iff.mpr hx).ne']
    nlinarith [cosh_sq_sub_sinh_sq x]
  have ht : Tendsto (fun t ↦ -log (1 + (cosh t)⁻¹)) atTop (𝓝 0) := by
    simpa using ((tendsto_cosh_atTop.inv_tendsto_atTop.const_add 1).log
      (by norm_num : (1 : ℝ) + 0 ≠ 0)).neg
  have hc : Continuous (fun t ↦ -log (1 + (cosh t)⁻¹)) :=
    (Continuous.log (continuous_const.add
      (continuous_cosh.inv₀ (fun _ ↦ (cosh_pos _).ne')))
      (fun t ↦ (by positivity : 0 < 1 + (cosh t)⁻¹).ne')).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt hd _ ht]
  · norm_num
  · exact fun x hx ↦ div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_cosh x)))
      (sinh_pos_iff.mpr hx).le

end TauCeti
