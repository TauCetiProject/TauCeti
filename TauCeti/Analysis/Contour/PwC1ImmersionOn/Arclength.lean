/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import TauCeti.Analysis.Contour.PwC1ImmersionOn
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.Arclength
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed

/-!
# The arclength parametrization of a planar curve that stops

A piecewise `C¹` curve in the plane whose speed vanishes at only finitely many times, at each of
which its unit tangent has one-sided limits, has an arclength parametrization that is a piecewise
`C¹` immersion (`IsPiecewiseC1On.isPwC1ImmersionOn_naturalParameterization`): it is piecewise `C¹`
with speed one (`IsPiecewiseC1On.exists_breakpoints_naturalParameterization`).
-/

public section

open Set Filter Topology

namespace TauCeti.Contour

/-- **The arclength parametrization of a planar curve that stops is an immersion.** Let `γ` be
piecewise `C¹` on `[a, b]`, with speed vanishing at only finitely many times, at each of which its
unit tangent `‖γ'‖⁻¹ • γ'` has one-sided limits. Then its natural parameterization is a piecewise
`C¹` immersion on the length interval. -/
theorem _root_.TauCeti.IsPiecewiseC1On.isPwC1ImmersionOn_naturalParameterization
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (hZ : {t ∈ Icc a b | deriv γ t = 0}.Finite)
    (hright : ∀ t ∈ Ico a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ t ∈ Ioc a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] t) (𝓝 v)) :
    IsPwC1ImmersionOn (naturalParameterization γ (Icc a b) a) 0
      (eVariationOn γ (Icc a b)).toReal := by
  obtain ⟨p, hp, hpieces⟩ := hγ.exists_breakpoints_naturalParameterization hZ hright hleft
  have hL : (0 : ℝ) ≤ (eVariationOn γ (Icc a b)).toReal := ENNReal.toReal_nonneg
  refine IsPwC1ImmersionOn.of_breakpoints ?_ p (by rwa [min_eq_left hL, max_eq_right hL])
    fun c d hcd hsub hdisj ↦ ?_
  · rcases lt_or_ge b a with hba | hab
    · rw [eVariationOn.subsingleton γ (by simp [Icc_eq_empty hba.not_ge]), ENNReal.toReal_zero,
        uIcc_self]
      exact continuousOn_singleton _ _
    · have hBV : BoundedVariationOn γ (Icc a b) := by
        simpa only [uIcc_of_le hab] using hγ.absolutelyContinuousOnInterval.boundedVariationOn
      exact (hBV.absolutelyContinuousOnInterval_naturalParameterization
        (by simpa only [uIcc_of_le hab] using hγ.continuousOn) hab).continuousOn
  · obtain ⟨hC, h1⟩ := hpieces c d hcd (uIcc_of_le hL ▸ hsub) hdisj
    exact ⟨hC, fun t ht ↦ norm_ne_zero_iff.1 (by rw [h1 t ht]; exact one_ne_zero)⟩

end TauCeti.Contour
