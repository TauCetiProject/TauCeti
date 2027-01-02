/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Interval integrals of resolvent transforms

For a family of probability measures on the real line, we bound the time integral of
`m_s(z) ∂_z m_s(z)` by `|Im z|⁻³ |b - a|` off the real axis. At every such point
we prove continuity in `z` under a measurability hypothesis on the integrand.
-/

public section

open Filter Set Complex
open scoped Topology

namespace MeasureTheory

/-- For every family of probability measures and `z` off the real axis, the integral
`∫ₐᵇ m_s(z) ∂_z m_s(z) ds` has norm at most `|Im z|⁻³ |b - a|`. If the integrand is not integrable
the integral is `0` by convention. -/
theorem norm_integral_resolventTransform_mul_deriv_le {μ : ℝ → Measure ℝ}
    [∀ t, IsProbabilityMeasure (μ t)] {z : ℂ}
    (hz : z.im ≠ 0) (a b : ℝ) :
    ‖∫ s in a..b, resolventTransform (μ s) z *
      deriv (resolventTransform (μ s)) z‖ ≤ (|z.im| ^ 3)⁻¹ * |b - a| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
  have h := norm_resolventTransform_mul_deriv_le (μ := μ u) hz
  rwa [probReal_univ, one_pow, mul_one, inv_pow] at h

/-- If the integrand `s ↦ m_s(w) ∂_w m_s(w)` of a family of probability measures is measurable for
all `w` near a nonreal point `z`, then `∫ₐᵇ m_s(w) ∂_w m_s(w) ds` is continuous at `z`. -/
theorem continuousAt_integral_resolventTransform_mul_deriv {ρ : ℝ → Measure ℝ}
    [∀ t, IsProbabilityMeasure (ρ t)] {z : ℂ} (hz : z.im ≠ 0) {a b : ℝ}
    (hm : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (fun s : ℝ ↦
      resolventTransform (ρ s) w * deriv (resolventTransform (ρ s)) w)
        (volume.restrict (uIoc a b))) :
    ContinuousAt (fun w ↦ ∫ s in a..b, resolventTransform (ρ s) w *
      deriv (resolventTransform (ρ s)) w) z := by
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ ↦ ((|z.im| / 2)⁻¹) ^ 3) hm ?_ intervalIntegrable_const
    (.of_forall fun s _ ↦ (continuousAt_resolventTransform_of_im_ne_zero hz).mul
      (analyticOnNhd_resolventTransform z hz).deriv.continuousAt)
  have hp := half_pos (abs_pos.mpr hz)
  filter_upwards [(continuous_im.tendsto z).abs.eventually_const_lt
    (half_lt_self (abs_pos.mpr hz))] with w hw
  refine .of_forall fun s _ ↦
    (norm_resolventTransform_mul_deriv_le (abs_pos.mp (hp.trans hw))).trans ?_
  rw [probReal_univ, one_pow, mul_one]
  gcongr

end MeasureTheory
