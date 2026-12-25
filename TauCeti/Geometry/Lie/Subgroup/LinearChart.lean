/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Conjugation
public import TauCeti.Geometry.Lie.Subgroup.TangentFrame
public import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# The exponential map on a subgroup tangent space

The exponential map on the tangent space of a closed subgroup is continuous.
Its image contains a neighborhood of the identity. The map intertwines
linear conjugation by a normalizer element with the subgroup automorphism
`normalizerMonoidHom`.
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

local instance finiteDimensionalCompleteSpaceLinearChart : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- The exponential in an injective representation lifts each tangent vector to
an element of the subgroup. -/
noncomputable def tangentExp (H : Subgroup G) (hρ : Function.Injective ρ)
    (v : linearTangent ρ H) : H :=
  ⟨linearExp ρ v, linearExp_mem hρ v.property⟩

section

variable (hρ : Function.Injective ρ)

@[simp] theorem coe_tangentExp (v : linearTangent ρ H) :
    (H.tangentExp hρ v : G) = linearExp ρ v := (rfl)

theorem map_tangentExp (v : linearTangent ρ H) :
    ρ (H.tangentExp hρ v) = TauCeti.expUnit (v : E) :=
  map_linearExp hρ v.property

@[simp] theorem tangentExp_zero : H.tangentExp hρ 0 = 1 := by
  apply Subtype.ext
  rw [coe_tangentExp, Submodule.coe_zero, linearExp_zero hρ, Subgroup.coe_one]

@[simp] theorem tangentExp_neg (v : linearTangent ρ H) :
    H.tangentExp hρ (-v) = (H.tangentExp hρ v)⁻¹ := by
  apply Subtype.ext
  apply hρ
  rw [map_tangentExp, Submodule.coe_neg, Subgroup.coe_inv, map_inv, map_tangentExp,
    TauCeti.expUnit_neg]

end

/-- The action of a normalizer element on the tangent space of the subgroup. -/
noncomputable def linearTangentConj (ρ : G →* Eˣ) (hn : s ∈ Subgroup.normalizer (H : Set G)) :
    linearTangent ρ H ≃ₗ[ℝ] linearTangent ρ H :=
  let e := LinearEquiv.ofEq _ _ (linearTangent_def ρ H)
  let a := linearLieSubalgebraAd (le_normalizer_map ρ (mem_map.mpr ⟨s, hn, rfl⟩))
  e.trans (a.toLinearEquiv.trans e.symm)

/-- In the ambient algebra the tangent action is conjugation by the image of `s`. -/
@[simp] theorem coe_linearTangentConj_apply (hn : s ∈ Subgroup.normalizer (H : Set G))
    (x : linearTangent ρ H) :
    (linearTangentConj ρ hn x : E) = (ρ s).val * x.val * ↑((ρ s)⁻¹) := by
  let z : (H.map ρ).linearLieSubalgebra :=
    ⟨x, mem_linearTangent_iff_mem_linearLieSubalgebra.mp x.property⟩
  exact linearLieSubalgebraAd_apply (le_normalizer_map ρ (mem_map.mpr ⟨s, hn, rfl⟩)) z

/-- The subgroup exponential intertwines the tangent action and conjugation in the subgroup. -/
theorem semiconj_tangentExp (hρ : Function.Injective ρ)
    (hn : s ∈ Subgroup.normalizer (H : Set G)) :
    Function.Semiconj (H.tangentExp hρ) (linearTangentConj ρ hn)
      (H.normalizerMonoidHom ⟨s, hn⟩) := by
  intro x
  apply Subtype.ext
  apply hρ
  rw [map_tangentExp, Subgroup.normalizerMonoidHom_apply_apply_coe,
    map_mul, map_mul, map_inv, map_tangentExp, coe_linearTangentConj_apply]
  exact TauCeti.expUnit_units_conj (ρ s) (x : E)

variable [TopologicalSpace G]

/-- For a topological embedding `ρ`, the subgroup exponential is continuous. -/
theorem continuous_tangentExp (H : Subgroup G) (hρ : Topology.IsEmbedding ρ) :
    Continuous (H.tangentExp hρ.injective) := by
  rw [Topology.IsEmbedding.subtypeVal.continuous_iff, hρ.continuous_iff]
  simp only [Function.comp_def, map_tangentExp]
  exact TauCeti.continuous_expUnit.comp continuous_subtypeVal

/-- The subgroup exponential covers a neighborhood of the identity in `H`. -/
theorem range_tangentExp_mem_nhds_one (hρ : Topology.IsClosedEmbedding ρ)
    (hc : IsClosed (H : Set G)) : range (H.tangentExp hρ.injective) ∈ 𝓝 (1 : H) := by
  obtain ⟨B, P, hB⟩ := TauCeti.exists_isTangentFrame (ρ := ρ) hc rfl
  apply Filter.mem_of_superset (hB.image_mem_nhds_one hρ zero_lt_one)
  rintro _ ⟨z, _, rfl⟩
  exact ⟨⟨B z, hB.mem z⟩, rfl⟩

end Subgroup
