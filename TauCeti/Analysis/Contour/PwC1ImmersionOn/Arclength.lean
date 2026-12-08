/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import TauCeti.Analysis.Contour.PwC1ImmersionOn
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.Arclength
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# The arclength parametrization of a planar curve that stops

Let `γ` be a piecewise `C¹` curve in the plane on `[a, b]` with `deriv γ t = 0` for only finitely
many `t ∈ [a, b]`. Such `t` include every point where `γ` is not differentiable, such as a corner,
since there `deriv γ` is `0` by convention; `a` and `b` are among them exactly when `deriv γ`
vanishes there. If at each such `t` the unit tangent `‖γ'‖⁻¹ • γ'` has a limit from the right if
`t < b`, and from the left if `a < t`, then the arclength parametrization of `γ` is a piecewise `C¹`
immersion (`IsPiecewiseC1On.isPwC1ImmersionOn_naturalParameterization`): it is continuous on the
length interval (`ContinuousOn.continuousOn_naturalParameterization`), and on every nondegenerate
closed piece off a finite set of breakpoints it is `C¹` with speed one
(`IsPiecewiseC1On.exists_breakpoints_naturalParameterization`). The arclength is computed on the
ordered interval `Set.Icc a b`, from `a`: for `b < a` the length interval is the point `0`, not a
reparametrization of the curve run backwards.
-/

public section

open Set Filter Topology

namespace TauCeti.Contour

/-- **The arclength parametrization of a planar curve that stops is an immersion.** Let `γ` be
piecewise `C¹` on `[a, b]`, with `deriv γ t = 0` for only finitely many `t ∈ [a, b]`, among them
every point where `γ` is not differentiable. At each such `t` let the unit tangent `‖γ'‖⁻¹ • γ'`
have a limit from the right if `t < b`, and from the left if `a < t`. Then its natural
parameterization, the arclength being computed on `Set.Icc a b` from `a`, is a piecewise `C¹`
immersion on the length interval; for `b < a` that interval is the point `0`. -/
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
  refine IsPwC1ImmersionOn.of_breakpoints (by
    rw [uIcc_of_le hL]
    exact hγ.continuousOn_Icc.continuousOn_naturalParameterization) p
    (by rwa [min_eq_left hL, max_eq_right hL]) fun c d hcd hsub hdisj ↦ ?_
  obtain ⟨hC, h1⟩ := hpieces c d hcd (uIcc_of_le hL ▸ hsub) hdisj
  exact ⟨hC, fun t ht ↦ norm_ne_zero_iff.1 (by rw [h1 t ht]; exact one_ne_zero)⟩

end TauCeti.Contour
