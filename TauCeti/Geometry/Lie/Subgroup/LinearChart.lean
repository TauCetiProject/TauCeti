/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# Exponential coordinates on a closed matrix subgroup

Use the Cartan chart for the image of the subgroup in the units of a
finite-dimensional real algebra. The exponential map covers a neighborhood
of the identity. Conjugation acts linearly in these coordinates.
-/

public section

open Set Filter TopologicalSpace NormedSpace
open scoped Topology

namespace Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E G : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  [Group G] {ρ : G →* Eˣ} {s : G} {H : Subgroup G}

local instance completeMatrixAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- An element that normalizes the subgroup preserves its Lie algebra. -/
theorem conjLinear_mem_of_normalizer (ρ : G →* Eˣ) (hn : s ∈ Subgroup.normalizer (H : Set G)) :
    ∀ x ∈ linearTangent ρ H, Units.conjLinear ℝ (ρ s) x ∈ linearTangent ρ H := by
  intro x hx
  rw [Units.conjLinear_apply]
  exact Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer
    (Subgroup.le_normalizer_map ρ (Subgroup.mem_map.mpr ⟨s, hn, rfl⟩)) hx

variable [TopologicalSpace G]

/-- Exponential coordinates for a closed subgroup cover a neighborhood of the identity. -/
theorem exists_matrix_chart (hρ : Topology.IsClosedEmbedding ρ)
    (hc : IsClosed (H : Set G)) :
    ∃ φ : linearTangent ρ H → H, Continuous φ ∧ range φ ∈ 𝓝 1 ∧
      ∀ x, (ρ (φ x) : E) = exp (x : E) := by
  have hk : IsClosed (H.map ρ : Set Eˣ) := hρ.isClosedMap _ hc
  have hmem (x : linearTangent ρ H) : ∃ g : H, ρ g = TauCeti.expUnit (x : E) := by
    have hx := (Subgroup.mem_linearLieSubalgebra_iff hk).mp x.property
    have ht := Subgroup.mem_linearLieAlgebra_iff.mp hx 1
    rw [one_smul] at ht
    obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp ht
    exact ⟨⟨g, hg⟩, he⟩
  choose φ hφ using hmem
  refine ⟨φ, ?_, ?_, fun x ↦ by rw [hφ, TauCeti.expUnit_coe]⟩
  · rw [Topology.IsEmbedding.subtypeVal.continuous_iff, hρ.isEmbedding.continuous_iff]
    simp only [Function.comp_def, hφ]
    exact TauCeti.continuous_expUnit.comp continuous_subtypeVal
  · let f (g : H) : H.map ρ := ⟨ρ g, Subgroup.mem_map.mpr ⟨g, g.property, rfl⟩⟩
    have hf : Continuous f := (hρ.continuous.comp continuous_subtypeVal).subtype_mk _
    have ht : Tendsto f (𝓝 1) (𝓝 1) := by
      simpa only [show f 1 = 1 from Subtype.ext (map_one ρ)] using hf.tendsto 1
    filter_upwards [ht.eventually ((H.map ρ).eventually_exists_expUnit_of_isClosed hk)]
      with g hg
    obtain ⟨X, hx, hX⟩ := hg
    have hv : X ∈ linearTangent ρ H := (Subgroup.mem_linearLieSubalgebra_iff hk).mpr hx
    exact ⟨⟨X, hv⟩, Subtype.ext (hρ.injective ((hφ ⟨X, hv⟩).trans hX))⟩

/-- The linear conjugation map and the subgroup automorphism agree in the chart. -/
theorem matrix_chart_semiconj [IsTopologicalGroup G] (hρ : Function.Injective ρ)
    (hn : s ∈ Subgroup.normalizer (H : Set G)) {φ : linearTangent ρ H → H}
    (he : ∀ x, (ρ (φ x) : E) = exp (x : E)) :
    Function.Semiconj φ ((Units.conjLinear ℝ (ρ s)).restrict
      (conjLinear_mem_of_normalizer ρ hn))
      (H.normalizerConj ⟨s, hn⟩) := by
  intro x
  apply Subtype.ext
  apply hρ
  apply Units.ext
  rw [he, Subgroup.coe_normalizerConj_apply, Subgroup.coe_inv, map_mul, map_mul, map_inv,
    Units.val_mul, Units.val_mul, he]
  rw [LinearMap.coe_restrict_apply, Units.conjLinear_apply]
  exact exp_units_conj (ρ s) (x : E)

end Subgroup
