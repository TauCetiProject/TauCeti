/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Measurability and subgroups

A measurable embedding carries the graph of a family of subgroups to the graph
of their images. This applies to stabilizers of measures and to other subgroups
that depend on a parameter.

For subgroups `H ≤ K`, the isomorphism between `H` as a subgroup of `K` and `H` is measurable in
both directions (`Subgroup.measurable_subgroupOfEquivOfLe`,
`Subgroup.measurable_subgroupOfEquivOfLe_symm`).
-/

public section

namespace Subgroup

variable {G Y Ω : Type*} [Group G] [MeasurableSpace G] [Group Y] [MeasurableSpace Y]
  [MeasurableSpace Ω]

/-- The images of a family of subgroups under a measurable embedding have a measurable graph
if the original family has a measurable graph. -/
@[to_additive /-- The images of a family of additive subgroups under a measurable embedding
have a measurable graph if the original family has a measurable graph. -/]
theorem measurableSet_mem_map_of_measurableSet {H : Ω → Subgroup G}
    (hH : MeasurableSet {p : G × Ω | p.1 ∈ H p.2}) {ρ : G →* Y} (hρ : MeasurableEmbedding ρ) :
    MeasurableSet {p : Y × Ω | p.1 ∈ (H p.2).map ρ} := by
  have he : MeasurableEmbedding (Prod.map ρ (id : Ω → Ω)) :=
    hρ.prodMap MeasurableEmbedding.id
  convert he.measurableSet_image.mpr hH using 1
  ext ⟨y, x⟩
  simp [Subgroup.mem_map, Set.mem_image]

/-- For `H ≤ K`, the isomorphism from `H` as a subgroup of `K` to `H` is measurable. -/
@[to_additive /-- For `H ≤ K`, the isomorphism from `H` as an additive subgroup of `K` to `H` is
measurable. -/]
theorem measurable_subgroupOfEquivOfLe {H K : Subgroup G} (h : H ≤ K) :
    Measurable (subgroupOfEquivOfLe h) :=
  (measurable_subtypeVal.comp measurable_subtypeVal).subtype_mk

/-- For `H ≤ K`, the isomorphism from `H` to `H` as a subgroup of `K` is measurable. -/
@[to_additive /-- For `H ≤ K`, the isomorphism from `H` to `H` as an additive subgroup of `K` is
measurable. -/]
theorem measurable_subgroupOfEquivOfLe_symm {H K : Subgroup G} (h : H ≤ K) :
    Measurable (subgroupOfEquivOfLe h).symm :=
  (measurable_subtypeVal.subtype_mk (h := fun a : H ↦ h a.property)).subtype_mk

end Subgroup
