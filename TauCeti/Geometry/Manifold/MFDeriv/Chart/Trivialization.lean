/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Chart derivatives in the tangent trivialization

Let `f : M → F` be a map from a `C¹` manifold to a normed space, read in the extended chart at `α`.
At the chart image of any point `x` of the chart, its derivative in the direction of a model vector
`v` is the manifold derivative of `f` at `x`, applied to the tangent vector at `x` whose coordinate
in the canonical trivialization of the tangent bundle at `α` is `v`.

This is the applied form of `TauCeti.fderivWithin_comp_extChartAt_symm`, with the tangent coordinate
change replaced by the inverse of the trivialization.

## Main results

* `TauCeti.fderivWithin_comp_extChartAt_symm_apply`: the derivative within `range I`, on manifolds
  possibly with boundary or corners.
* `TauCeti.fderiv_comp_extChartAt_symm_apply`: the derivative, on boundaryless manifolds.
-/

public section

open Bundle Set
open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On a `C¹` manifold, possibly with boundary or corners, the Fréchet derivative within `range I`
of `f : M → F` read in an extended chart whose source contains `x` is the manifold derivative of `f`
at `x`, applied to the tangent vector with the given coordinates in that chart. The chart need not
be centred at `x`, and `f` need not be differentiable. -/
theorem fderivWithin_comp_extChartAt_symm_apply {f : M → F} {x : M} (α : M)
    (hx : x ∈ (extChartAt I α).source) (v : E) :
    fderivWithin 𝕜 (f ∘ (extChartAt I α).symm) (range I) (extChartAt I α x) v =
      mvfderiv I f x ((trivializationAt E (TangentSpace I) α).symm x v) := by
  have hx' : x ∈ (chartAt H α).source := by rwa [← extChartAt_source I]
  have hb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [← Bundle.Trivialization.symmL_apply (R := 𝕜) _ hb,
    TangentBundle.symmL_trivializationAt_eq_core hx', tangentBundleCore_coordChange_achart,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact DFunLike.congr_fun (fderivWithin_comp_extChartAt_symm α hx) v

/-- On a boundaryless `C¹` manifold, the Fréchet derivative of `f : M → F` read in an extended chart
whose source contains `x` is the manifold derivative of `f` at `x`, applied to the tangent vector
with the given coordinates in that chart. The chart need not be centred at `x`, and `f` need not be
differentiable. -/
theorem fderiv_comp_extChartAt_symm_apply [I.Boundaryless] {f : M → F} {x : M} (α : M)
    (hx : x ∈ (extChartAt I α).source) (v : E) :
    fderiv 𝕜 (f ∘ (extChartAt I α).symm) (extChartAt I α x) v =
      mvfderiv I f x ((trivializationAt E (TangentSpace I) α).symm x v) := by
  rw [← fderivWithin_univ, ← I.range_eq_univ, fderivWithin_comp_extChartAt_symm_apply α hx]

end TauCeti
