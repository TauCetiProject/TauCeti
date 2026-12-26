/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Group.Pointwise
import TauCeti.Algebra.Group.Subgroup.Pointwise.Set

/-!
# Measurable sets and subgroups

The product of a countable subgroup and a measurable set is measurable
(`Subgroup.measurableSet_coe_mul`).

A measurable embedding carries the graph of a family of subgroups to the graph
of their images (`Subgroup.measurableSet_mem_map_of_measurableSet`). This applies
to stabilizers of measures and to other subgroups that depend on a parameter.
-/

public section

open scoped Pointwise

namespace Subgroup

/-- The product of a countable subgroup and a measurable set is measurable. -/
@[to_additive /-- The sum of a countable additive subgroup and a measurable set is measurable. -/]
theorem measurableSet_coe_mul {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (H : Subgroup G) [Countable H] {s : Set G} (hs : MeasurableSet s) :
    MeasurableSet ((H : Set G) * s) := by
  rw [H.coe_mul_eq_iUnion_smul]
  exact .iUnion fun h ↦ hs.const_smul h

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

end Subgroup
