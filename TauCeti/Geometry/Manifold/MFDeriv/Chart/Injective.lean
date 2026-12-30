/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Injectivity of the differential in charts

The differential of a map between `C¹` manifolds is injective at a point exactly when the
derivative of its coordinate expression, in any preferred charts around the point and its image,
is injective: the tangent coordinate changes relating the two are invertible
(`ContinuousAt.injective_fderivWithin_extChartAt_comp_extChartAt_symm_iff`).
-/

public section

open Function Set
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The coordinate expression of a map between manifolds in arbitrary preferred charts at `β` and
`α` has injective derivative within the model range at the chart image of `x` exactly when the
map has injective manifold derivative at `x`. -/
theorem ContinuousAt.injective_fderivWithin_extChartAt_comp_extChartAt_symm_iff
    {f : M → M'} {x : M} (hc : ContinuousAt f x) {β : M} {α : M'}
    (hx : x ∈ (extChartAt I β).source) (hfx : f x ∈ (extChartAt I' α).source) :
    Injective (fderivWithin 𝕜 (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I)
      (extChartAt I β x)) ↔ Injective (mfderiv I I' f x) := by
  have hx' : x ∈ (chartAt H β).source := by rwa [← extChartAt_source I]
  have hfx' : f x ∈ (chartAt H' α).source := by rwa [← extChartAt_source I']
  rw [hc.fderivWithin_extChartAt_comp_extChartAt_symm hx hfx]
  -- Both tangent coordinate changes are invertible, so they do not affect injectivity.
  have hT : Bijective (tangentCoordChange I' (f x) α (f x)) :=
    (tangentBundleCore I' M').coordChange_bijective (i := achart H' (f x)) (j := achart H' α)
      (mem_chart_source H' (f x)) hfx'
  have hS : Bijective (tangentCoordChange I β x x) :=
    (tangentBundleCore I M).coordChange_bijective (i := achart H β) (j := achart H x)
      hx' (mem_chart_source H x)
  -- The tangent spaces are the model spaces by definition, so the composite applies pointwise.
  exact (hT.injective.of_comp_iff (mfderiv I I' f x ∘ tangentCoordChange I β x x)).trans
    (Injective.of_comp_iff' _ hS)
