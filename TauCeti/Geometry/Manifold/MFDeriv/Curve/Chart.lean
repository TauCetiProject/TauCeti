/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Velocities of curves read in charts

Let `γ` be a curve in a manifold whose value at `t` is in the domain of the preferred chart at `x`.
The derivative at `t` of the coordinate curve is the coordinate vector of the velocity of `γ` in the
trivialization of the tangent bundle at `x`.

## Main results

* `ContinuousAt.symmL_deriv_extChartAt_comp` and `ContinuousAt.deriv_extChartAt_comp`: velocities
  and derivatives of coordinate curves.
-/

public section

open Bundle Set
open scoped Manifold

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {γ : 𝕜 → M}

/-- The inverse of the trivialization at `x` maps the derivative of a curve read in the chart at `x`
to the velocity of the curve. Differentiability is not needed: otherwise both sides vanish. -/
theorem _root_.ContinuousAt.symmL_deriv_extChartAt_comp {t : 𝕜} {x : M} (hγ : ContinuousAt γ t)
    (hx : γ t ∈ (extChartAt I x).source) :
    (trivializationAt E (TangentSpace I) x).symmL 𝕜 (γ t) (deriv (extChartAt I x ∘ γ) t) =
      curveVelocity I γ t := by
  rw [curveVelocity_apply, ← fderiv_apply_one_eq_deriv]
  exact hγ.symmL_fderiv_extChartAt_comp_apply hx 1

/-- The derivative of a curve read in the chart at `x` is the coordinate vector of its velocity in
the trivialization at `x`. -/
theorem _root_.ContinuousAt.deriv_extChartAt_comp {t : 𝕜} {x : M} (hγ : ContinuousAt γ t)
    (hx : γ t ∈ (extChartAt I x).source) :
    deriv (extChartAt I x ∘ γ) t =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 (γ t)
        (curveVelocity I γ t) := by
  rw [← hγ.symmL_deriv_extChartAt_comp hx, Trivialization.continuousLinearMapAt_symmL]
  rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]

end TauCeti.Manifold
