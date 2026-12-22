/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.TangentFrame
public import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# The exponential map on a subgroup tangent space

The exponential map on the tangent space of a closed subgroup is continuous.
Its image contains a neighborhood of the identity. The map intertwines
linear conjugation by a normalizer element with the subgroup automorphism
`normalizerConj`.
-/

public section

open Set Filter TopologicalSpace NormedSpace
open scoped Topology

open TauCeti

namespace Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E G : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  [Group G] {ρ : G →* Eˣ} {s : G} {H : Subgroup G}

local instance completeMatrixAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

variable [TopologicalSpace G]

/-- The subgroup exponential in the given representation. -/
noncomputable def tangentExp (hρ : Topology.IsClosedEmbedding ρ) (hc : IsClosed (H : Set G))
    (v : linearTangent ρ H) : H :=
  ⟨linearExp ρ v, (linearExp_mem hρ hc v.property)⟩

variable (hρ : Topology.IsClosedEmbedding ρ) (hc : IsClosed (H : Set G))

@[simp] theorem coe_tangentExp (v : linearTangent ρ H) :
    (tangentExp hρ hc v : G) = linearExp ρ v := (rfl)

theorem map_tangentExp (v : linearTangent ρ H) :
    ρ (tangentExp hρ hc v) = TauCeti.expUnit (v : E) :=
  (map_linearExp hρ hc v.property)

@[simp] theorem tangentExp_zero : tangentExp hρ hc 0 = 1 := by
  apply Subtype.ext
  rw [coe_tangentExp, Submodule.coe_zero, linearExp_zero hρ.injective, Subgroup.coe_one]

@[simp] theorem tangentExp_neg (v : linearTangent ρ H) :
    tangentExp hρ hc (-v) = (tangentExp hρ hc v)⁻¹ := by
  apply Subtype.ext
  apply hρ.injective
  rw [map_tangentExp, Submodule.coe_neg, Subgroup.coe_inv, map_inv, map_tangentExp,
    TauCeti.expUnit_neg]

theorem continuous_tangentExp : Continuous (tangentExp hρ hc) := by
  rw [Topology.IsEmbedding.subtypeVal.continuous_iff, hρ.isEmbedding.continuous_iff]
  simp only [Function.comp_def, map_tangentExp]
  exact TauCeti.continuous_expUnit.comp continuous_subtypeVal

/-- The subgroup exponential covers a neighborhood of the identity in `H`. -/
theorem range_tangentExp_mem_nhds_one : range (tangentExp hρ hc) ∈ 𝓝 (1 : H) := by
  obtain ⟨B, P, hB⟩ := TauCeti.exists_isTangentFrame (ρ := ρ) hc rfl
  apply Filter.mem_of_superset (hB.image_mem_nhds_one hρ zero_lt_one)
  rintro _ ⟨z, _, rfl⟩
  exact ⟨⟨B z, hB.mem z⟩, rfl⟩

/-- The subgroup exponential intertwines linear conjugation and subgroup conjugation. -/
theorem tangentExp_semiconj [SeparatelyContinuousMul G] (hn : s ∈ Subgroup.normalizer (H : Set G)) :
    Function.Semiconj (tangentExp hρ hc) ((Units.conjLinear ℝ (ρ s)).restrict
      (conjLinear_mem_linearTangent_of_mem_normalizer ρ hn)) (H.normalizerConj ⟨s, hn⟩) := by
  intro x
  apply Subtype.ext
  apply hρ.injective
  rw [map_tangentExp, Subgroup.coe_normalizerConj_apply, Subgroup.coe_inv,
    map_mul, map_mul, map_inv, map_tangentExp, LinearMap.coe_restrict_apply,
    Units.conjLinear_apply]
  exact TauCeti.expUnit_units_conj (ρ s) (x : E)

end Subgroup
