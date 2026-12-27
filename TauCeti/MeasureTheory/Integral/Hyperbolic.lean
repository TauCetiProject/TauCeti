/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integrals involving the hyperbolic cosecant

The tail integral of `1 / sinh x` above a positive cutoff reduces to a logarithm.
On the full positive half-line, `(1 - (cosh x)⁻¹) / sinh x` integrates to `log 2`.
This value gives a lower bound for the first archimedean integral in Poitou's
discriminant estimate. See `TauCeti.MeasureTheory.Integral.Cosh` for the secant tail.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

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

/-- The integral of `(1 - (cosh x)⁻¹) / sinh x` over the positive half-line is `log 2`.
The numerator cancels the singularity at zero. -/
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
