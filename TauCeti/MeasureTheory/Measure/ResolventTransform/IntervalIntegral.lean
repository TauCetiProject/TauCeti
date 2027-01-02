/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Interval integrals of resolvent transforms

For a family of probability measures on the real line, we bound the time integral of
`m_s(z) ∂_z m_s(z)` by `|Im z|⁻³ |b - a|` off the real axis. In the upper half-plane
we prove continuity in `z` under a measurability hypothesis on the integrand.
-/

public section

open Filter Set Complex
open scoped NNReal

namespace MeasureTheory

/-- For every family of probability measures and `z` off the real axis, the integral
`∫ₐᵇ m_s(z) ∂_z m_s(z) ds` has norm at most `|Im z|⁻³ |b - a|`. If the integrand is not integrable
the integral is `0` by convention. -/
theorem norm_integral_resolventTransform_mul_deriv_le {μ : ℝ≥0 → Measure ℝ}
    [∀ t, IsProbabilityMeasure (μ t)] {z : ℂ}
    (hz : z.im ≠ 0) (a b : ℝ) :
    ‖∫ s in a..b, resolventTransform (μ s.toNNReal) z *
      deriv (resolventTransform (μ s.toNNReal)) z‖ ≤ (|z.im| ^ 3)⁻¹ * |b - a| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
  have h := norm_resolventTransform_mul_deriv_le (μ := μ u.toNNReal) hz
  rwa [probReal_univ, one_pow, mul_one, inv_pow] at h

/-- If the integrand `s ↦ m_s(w) ∂_w m_s(w)` of a family of probability measures is measurable for
every `w` in the upper half-plane, then `∫₀ᵇ m_s(w) ∂_w m_s(w) ds` is continuous in `w`. -/
theorem continuousAt_integral_resolventTransform_mul_deriv {ρ : ℝ≥0 → Measure ℝ}
    [∀ t, IsProbabilityMeasure (ρ t)] {z : ℂ} (hz : 0 < z.im) {b : ℝ}
    (hm : ∀ w : ℂ, 0 < w.im → AEStronglyMeasurable (fun s : ℝ ↦
      resolventTransform (ρ s.toNNReal) w * deriv (resolventTransform (ρ s.toNNReal)) w)
        (volume.restrict (uIoc 0 b))) :
    ContinuousAt (fun w ↦ ∫ s in (0 : ℝ)..b, resolventTransform (ρ s.toNNReal) w *
      deriv (resolventTransform (ρ s.toNNReal)) w) z := by
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ ↦ (|z.im / 2|⁻¹) ^ 3) ?_ ?_ intervalIntegrable_const
    (.of_forall fun s _ ↦ (continuousAt_resolventTransform_of_im_ne_zero hz.ne').mul
      (analyticOnNhd_resolventTransform_setOf_im_pos z hz).deriv.continuousAt)
  · filter_upwards [(isOpen_im_gt 0).mem_nhds hz] with w hw using hm w hw
  · filter_upwards [(continuous_im.tendsto z).eventually_const_lt (half_lt_self hz)] with w hw
    have hw' : 0 < w.im := (half_pos hz).trans hw
    refine .of_forall fun s _ ↦ (norm_resolventTransform_mul_deriv_le hw'.ne').trans ?_
    rw [probReal_univ, one_pow, mul_one, abs_of_pos hw', abs_of_pos (half_pos hz)]
    gcongr

end MeasureTheory
