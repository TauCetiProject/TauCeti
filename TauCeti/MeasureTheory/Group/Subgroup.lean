/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.MeasureTheory.Group.Measure

/-!
# Measurability, measures and subgroups

A measurable embedding carries the graph of a family of subgroups to the graph
of their images. This applies to stabilizers of measures and to other subgroups
that depend on a parameter.

For subgroups `H ≤ K`, the isomorphism between `H` as a subgroup of `K` and `H` is measurable in
both directions (`Subgroup.measurable_subgroupOfEquivOfLe`,
`Subgroup.measurable_subgroupOfEquivOfLe_symm`). It carries a measure on `H` to the measure
`Subgroup.measureSubgroupOf` on `H` as a subgroup of `K`, and right invariance, finiteness on
compact sets and positivity on nonempty open sets pass to that measure.
-/

public section

open MeasureTheory Measure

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

section Transport

variable {H K : Subgroup G}

/-- A measure on `H`, viewed as a measure on `H` as a subgroup of `K`, for `H ≤ K`. -/
@[to_additive /-- A measure on `H`, viewed as a measure on `H` as an additive subgroup of `K`, for
`H ≤ K`. -/]
noncomputable def measureSubgroupOf (h : H ≤ K) (ν : Measure H) : Measure (H.subgroupOf K) :=
  ν.map (subgroupOfEquivOfLe h).symm

@[to_additive]
theorem measureSubgroupOf_def (h : H ≤ K) (ν : Measure H) :
    measureSubgroupOf h ν = ν.map (subgroupOfEquivOfLe h).symm :=
  (rfl)

/-- For `H ≤ K`, the isomorphism from `H` to `H` as a subgroup of `K` carries `ν` to
`Subgroup.measureSubgroupOf h ν`. -/
@[to_additive /-- For `H ≤ K`, the isomorphism from `H` to `H` as an additive subgroup of `K`
carries `ν` to `AddSubgroup.measureAddSubgroupOf h ν`. -/]
theorem measurePreserving_subgroupOfEquivOfLe_symm (h : H ≤ K) (ν : Measure H) :
    MeasurePreserving (subgroupOfEquivOfLe h).symm ν (measureSubgroupOf h ν) :=
  ⟨measurable_subgroupOfEquivOfLe_symm h, (measureSubgroupOf_def h ν).symm⟩

variable [TopologicalSpace G]

/-- `Subgroup.measureSubgroupOf` as the image under a homeomorphism. The homeomorphism and
`(subgroupOfEquivOfLe h).symm` are the same function by definition. -/
@[to_additive /-- `AddSubgroup.measureAddSubgroupOf` as the image under a homeomorphism. The
homeomorphism and `(addSubgroupOfEquivOfLe h).symm` are the same function by definition. -/]
theorem measureSubgroupOf_eq_map_homeomorph (h : H ≤ K) (ν : Measure H) :
    measureSubgroupOf h ν = ν.map (subgroupOfContinuousMulEquivOfLe h).symm.toHomeomorph :=
  (rfl)

variable [BorelSpace G]

@[to_additive]
instance isMulRightInvariant_measureSubgroupOf [IsTopologicalGroup G] (h : H ≤ K) (ν : Measure H)
    [ν.IsMulRightInvariant] : (measureSubgroupOf h ν).IsMulRightInvariant := by
  rw [measureSubgroupOf_def]
  exact isMulRightInvariant_map (subgroupOfEquivOfLe h).symm.toMulHom
    (measurable_subgroupOfEquivOfLe_symm h) (subgroupOfEquivOfLe h).symm.surjective

@[to_additive]
instance isFiniteMeasureOnCompacts_measureSubgroupOf (h : H ≤ K) (ν : Measure H)
    [IsFiniteMeasureOnCompacts ν] : IsFiniteMeasureOnCompacts (measureSubgroupOf h ν) := by
  rw [measureSubgroupOf_eq_map_homeomorph]
  exact IsFiniteMeasureOnCompacts.map ν _

@[to_additive]
instance isOpenPosMeasure_measureSubgroupOf (h : H ≤ K) (ν : Measure H) [ν.IsOpenPosMeasure] :
    (measureSubgroupOf h ν).IsOpenPosMeasure := by
  rw [measureSubgroupOf_eq_map_homeomorph]
  exact (Homeomorph.continuous _).isOpenPosMeasure_map (Homeomorph.surjective _)

end Transport

end Subgroup
