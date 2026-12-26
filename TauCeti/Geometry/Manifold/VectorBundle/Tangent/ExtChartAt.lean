/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The derivative of the extended chart near its centre

Near a point `x`, the derivative of a map into the model space with the germ of the extended chart
at `x` is the canonical tangent-bundle trivialization at `x`: both read tangent vectors in the
chart at `x` (`Filter.EventuallyEq.eventually_mvfderiv_eq_continuousLinearMapAt`). At `x` itself
this is `TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt`, where the trivialization is the
identity.
-/

public section

open Bundle Filter Manifold
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Near `x`, a map `f` into the model space with the germ of the extended chart at `x` has as
derivative the canonical tangent trivialization at `x`: it reads tangent vectors in the chart at
`x`. At `x` itself this is `TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt`. -/
theorem Filter.EventuallyEq.eventually_mvfderiv_eq_continuousLinearMapAt {f : M → E}
    {x : M} (hf : f =ᶠ[𝓝 x] extChartAt I x) :
    ∀ᶠ y in 𝓝 x,
      mvfderiv I f y = (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 y := by
  filter_upwards [hf.eventuallyEq_nhds,
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hfy hy
  ext v
  rw [hfy.mvfderiv_eq, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, ← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  -- The two sides differ only in reading the tangent space of `E` at the chart image of `y` as `E`.
  rfl
