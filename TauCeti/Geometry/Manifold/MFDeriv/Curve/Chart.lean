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

* `TauCeti.Manifold.mdifferentiableAt_of_curveVelocity_ne_zero`: a curve is differentiable where its
  velocity is nonzero.
* `ContinuousAt.symmL_deriv_extChartAt_comp` and `ContinuousAt.deriv_extChartAt_comp`: velocities
  and derivatives of coordinate curves.
* `MDifferentiableAt.differentiableAt_extChartAt_comp`: differentiability in coordinates.
-/

public section

open Bundle Set
open scoped Manifold

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ : 𝕜 → M}

/-- A curve with nonzero velocity at `t` is differentiable there. -/
theorem mdifferentiableAt_of_curveVelocity_ne_zero {t : 𝕜} (h : curveVelocity I γ t ≠ 0) :
    MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t :=
  not_imp_comm.1 curveVelocity_eq_zero_of_not_mdifferentiableAt h

variable [IsManifold I 1 M]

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

/-- The reading of a differentiable map from a normed space in a chart is differentiable wherever
the value of the map is in the domain of the chart. -/
theorem _root_.MDifferentiableAt.differentiableAt_extChartAt_comp {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : F → M} {z : F} {x : M}
    (hf : MDifferentiableAt 𝓘(𝕜, F) I f z) (hx : f z ∈ (extChartAt I x).source) :
    DifferentiableAt 𝕜 (extChartAt I x ∘ f) z :=
  mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).comp z hf)

end TauCeti.Manifold
