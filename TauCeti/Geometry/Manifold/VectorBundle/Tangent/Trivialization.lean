/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The inverse tangent trivialization

The preferred chart determines the inverse tangent trivialization on each fibre.
Expressing it in the model space gives a single formula valid inside and outside the chart.
-/

public section

open Bundle Manifold
open scoped Manifold

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

open Classical in
/-- The inverse tangent trivialization at `x`, read in the model space over `z`, is the
tangent coordinate change on the chart source and the zero map outside it. -/
theorem symmL_trivializationAt_eq_ite {x z : M} :
    (trivializationAt E (TangentSpace I) x).symmL 𝕜 z =
      (if z ∈ (chartAt H x).source then tangentCoordChange I x z z else 0 : E →L[𝕜] E) := by
  split_ifs with hz
  · exact TangentBundle.symmL_trivializationAt_eq_core hz
  · ext u
    exact Trivialization.symmL_apply_of_notMem _ (by simpa using hz) u

end TauCeti.Manifold
