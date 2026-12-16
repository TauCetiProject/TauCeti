/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Extended charts as partial homeomorphisms

Mathlib's extended chart `extChartAt I x` is a `PartialEquiv` between a manifold and its model
vector space, continuous on its source with inverse continuous on its target. It is therefore a
`PartialHomeomorph`, `TauCeti.extChartAtPartialHomeomorph I x`, whose target need not be open: it
may reach the boundary of the model range. This is the form in which the general API of partial
homeomorphisms (embeddings, transport of measures and function classes) applies to charts of
manifolds with or without boundary. Its underlying map, inverse, source and target are those of
the extended chart, by the lemmas below.

For a restriction of the extended chart, the inverse agrees on the smaller target
(`TauCeti.symm_eq_extChartAt_symm`). A bound on the source gives a bound on that target
(`TauCeti.target_subset_inter_preimage_baseSet`).
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The extended chart at `x` as a partial homeomorphism between `M` and the model vector space.
Its target need not be open: it may reach the boundary of the model range. -/
def extChartAtPartialHomeomorph (x : M) : PartialHomeomorph M E where
  toPartialEquiv := extChartAt I x
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x

/-- The underlying partial equivalence is the extended chart. -/
@[simp]
theorem extChartAtPartialHomeomorph_toPartialEquiv (x : M) :
    (extChartAtPartialHomeomorph I x).toPartialEquiv = extChartAt I x :=
  (rfl)

/-- The forward map is the extended chart. -/
@[simp]
theorem extChartAtPartialHomeomorph_coe (x : M) :
    ⇑(extChartAtPartialHomeomorph I x) = extChartAt I x :=
  (rfl)

/-- The inverse map is the inverse of the extended chart. -/
@[simp]
theorem extChartAtPartialHomeomorph_coe_symm (x : M) :
    ⇑(extChartAtPartialHomeomorph I x).symm = (extChartAt I x).symm :=
  (rfl)

/-- The source is the source of the extended chart. -/
theorem extChartAtPartialHomeomorph_source (x : M) :
    (extChartAtPartialHomeomorph I x).source = (extChartAt I x).source :=
  (rfl)

/-- The target is the target of the extended chart. -/
theorem extChartAtPartialHomeomorph_target (x : M) :
    (extChartAtPartialHomeomorph I x).target = (extChartAt I x).target :=
  (rfl)

variable {I} {α : M} (c : OpenPartialHomeomorph M E)

/-- A restriction of the extended chart at `α` has the same inverse on its target. -/
theorem symm_eq_extChartAt_symm (hs : c.source ⊆ (extChartAt I α).source)
    (hcα : ∀ x ∈ c.source, c x = extChartAt I α x) {y : E} (hy : y ∈ c.target) :
    c.symm y = (extChartAt I α).symm y := by
  have hx := c.map_target hy
  rw [← c.right_inv hy, c.left_inv hx, hcα _ hx, (extChartAt I α).left_inv (hs hx)]

/-- If the source of a restricted chart lies in a set `baseSet`, its target lies in the
extended chart target over that set. In particular, `baseSet` may be a trivialization domain. -/
theorem target_subset_inter_preimage_baseSet {baseSet : Set M}
    (hs : c.source ⊆ (chartAt H α).source ∩ baseSet)
    (hcα : ∀ x ∈ c.source, c x = extChartAt I α x) :
    c.target ⊆ (extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' baseSet := by
  intro y hy
  have hx := c.map_target hy
  have hxs : c.symm y ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact (hs hx).1
  rw [← c.right_inv hy, hcα _ hx]
  exact ⟨(extChartAt I α).map_source hxs, by
    rw [Set.mem_preimage, (extChartAt I α).left_inv hxs]
    exact (hs hx).2⟩

end TauCeti
