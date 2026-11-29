/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Decay of the normalized Schwarz integral

For Lebesgue-integrable data, the norm of the normalized Schwarz integral is bounded by
the integral of the norm divided by `π |Im z|`. The integral therefore tends to zero as
the imaginary part tends to infinity, uniformly in the real part.
-/

public section

open Complex Filter MeasureTheory Topology
open scoped Real

namespace TauCeti

/-- Off the real axis the normalized Schwarz integral is bounded by the `L¹` norm of the data
divided by `π |Im z|`. -/
theorem norm_upperHalfPlaneSchwarzIntegralFunNormalized_le {h : ℝ → ℂ}
    (hh : Integrable h) {z : ℂ} (hz : z.im ≠ 0) :
    ‖upperHalfPlaneSchwarzIntegralFunNormalized h z‖ ≤ (∫ x, ‖h x‖) / (π * |z.im|) := by
  have hkernel (x : ℝ) : |z.im| ≤ ‖(x : ℂ) - z‖ := by
    simpa only [sub_im, ofReal_im, zero_sub, abs_neg] using abs_im_le_norm ((x : ℂ) - z)
  have hpoint (x : ℝ) : ‖h x / ((x : ℂ) - z)‖ ≤ ‖h x‖ / |z.im| := by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hz) (hkernel x)
  have hbound := integral_mono (integrable_div_ofReal_sub hh hz).norm
    (hh.norm.div_const |z.im|) hpoint
  calc
    ‖upperHalfPlaneSchwarzIntegralFunNormalized h z‖ =
        π⁻¹ * ‖∫ x, h x / ((x : ℂ) - z)‖ := by
      rw [upperHalfPlaneSchwarzIntegralFunNormalized_def, norm_mul, norm_inv, norm_mul,
        norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    _ ≤ π⁻¹ * ∫ x, ‖h x‖ / |z.im| :=
      mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hbound)
        (inv_nonneg.mpr Real.pi_pos.le)
    _ = (∫ x, ‖h x‖) / (π * |z.im|) := by
      rw [integral_div]
      ring

/-- The normalized Schwarz integral of Lebesgue-integrable data tends to zero as the imaginary
part tends to infinity. -/
theorem tendsto_upperHalfPlaneSchwarzIntegralFunNormalized_of_tendsto_im
    {h : ℝ → ℂ} (hh : Integrable h) {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto (fun i ↦ (z i).im) l atTop) :
    Tendsto (fun i ↦ upperHalfPlaneSchwarzIntegralFunNormalized h (z i)) l (𝓝 0) := by
  have hb : Tendsto (fun i ↦ (∫ x, ‖h x‖) / (π * (z i).im)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hz.const_mul_atTop Real.pi_pos)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hz.eventually_gt_atTop (0 : ℝ)] with i hi
  simpa only [abs_of_pos hi] using
    norm_upperHalfPlaneSchwarzIntegralFunNormalized_le hh hi.ne'

end TauCeti
