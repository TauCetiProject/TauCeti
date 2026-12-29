/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne

/-!
# One-forms in tangent coordinates

A smooth one-form `α` gives at each point `x` a linear functional `α_x` on `T_x M`
(`TauCeti.SmoothForm.degreeOneEquiv`). Read in the preferred trivialization of the tangent bundle
at `x₀`, whose base set contains `x`, this functional is `α_x` composed with the inverse
trivialization (`TauCeti.SmoothForm.inCoordinates_degreeOneEquiv_apply`). Coordinate expressions of
this form are the ones whose smoothness `TauCeti.SmoothForm.contMDiff_degreeOneEquiv_comp`
describes.
-/

public section

open Bundle

namespace TauCeti.SmoothForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In the tangent coordinates at `x₀`, a one-form at a point `x` of the base set is read through
the inverse trivialization. -/
theorem inCoordinates_degreeOneEquiv_apply (α : SmoothForm I M F 1) {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (a : E) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) F (Trivial M F) x₀ x x₀ x
        (degreeOneEquiv α x) a =
      (degreeOneEquiv α x : E →L[ℝ] F) ((trivializationAt E (TangentSpace I) x₀).symm x a) := by
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_apply _ hx]

end TauCeti.SmoothForm
