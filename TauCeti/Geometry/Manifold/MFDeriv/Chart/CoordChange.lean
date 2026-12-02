/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Derivatives of extended chart transitions

On a boundaryless manifold, the total Fréchet derivative of the change of extended charts at the
chart image of a point `z` equals the tangent coordinate change at `z`, for every `z`
(`TauCeti.fderiv_extChartAt_comp_extChartAt_symm`). When `z` lies in both chart sources, this is
the derivative of the geometric chart transition at the chart image of `z`.
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- On a boundaryless manifold, the total Fréchet derivative of the change of extended charts from
`x` to `y`, at the image of `z` under the chart at `x`, equals the tangent coordinate change from
`x` to `y` at `z`. Both expressions are total and agree for every `z`; when `z` lies in the sources
of both charts, they are the derivative of the geometric chart transition at the chart image of
`z`. -/
theorem fderiv_extChartAt_comp_extChartAt_symm [I.Boundaryless] (x y z : M) :
    fderiv 𝕜 (extChartAt I y ∘ (extChartAt I x).symm) (extChartAt I x z) =
      tangentCoordChange I x y z := by
  rw [tangentCoordChange_def, I.range_eq_univ, fderivWithin_univ]

end TauCeti
