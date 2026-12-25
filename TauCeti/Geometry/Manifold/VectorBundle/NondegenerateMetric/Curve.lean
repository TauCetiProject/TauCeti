/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Nondegenerate metrics on velocities of curves

Let `g` be a nondegenerate metric of any signature on a manifold and `γ` a curve. In a chart the
square `g(γ', γ')` of the velocity is the chart metric evaluated on the derivative of `γ` read in
the chart.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.apply_curveVelocity_eq_chartMetric`: the square of
  the velocity in a chart.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {γ : ℝ → M} {t : ℝ}

/-- At a parameter where the curve `γ` is continuous, with value in the chart at `x₀`, the square of
its velocity is the square, for the chart metric at `x₀`, of the derivative of `γ` read in this
chart. If `γ` is not differentiable there, both sides are `0`. -/
theorem apply_curveVelocity_eq_chartMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {x₀ : M} (hc : ContinuousAt γ t)
    (hsrc : γ t ∈ (extChartAt I x₀).source) :
    g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) =
      g.chartMetric x₀ (extChartAt I x₀ (γ t)) (deriv (extChartAt I x₀ ∘ γ) t)
        (deriv (extChartAt I x₀ ∘ γ) t) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hsrc' : γ t ∈ (chartAt H x₀).source := by rwa [extChartAt_source] at hsrc
  have hv : (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ (γ t)
      (curveVelocity I γ t) = deriv (extChartAt I x₀ ∘ γ) t := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hsrc', curveVelocity_apply]
    exact (hc.fderiv_extChartAt_comp_apply hsrc 1).symm.trans fderiv_apply_one_eq_deriv
  rw [g.apply_eq_chartMetric_continuousLinearMapAt hsrc, hv]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
