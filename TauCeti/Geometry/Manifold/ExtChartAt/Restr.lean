/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Extensions of restricted charts

Restricting a chart `φ` of a manifold to a set `s` shrinks the target of its extension
`φ.extend I` to the model vector space (`OpenPartialHomeomorph.extend_restr_target_subset`). So an
equation that holds on the target of an extended chart still holds on the target of the extension of
every restriction of the chart. For the preferred chart at a point of an open set `U`, restricted to
`U`, `TopologicalSpace.Opens.extend_restr_chartAt_target` computes the target.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]

/-- The target of the extension of a restricted chart lies in the target of the extension of the
chart. -/
theorem OpenPartialHomeomorph.extend_restr_target_subset (φ : OpenPartialHomeomorph M H)
    (s : Set M) : ((φ.restr s).extend I).target ⊆ (φ.extend I).target := by
  simp; grind
