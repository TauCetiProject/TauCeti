/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent
public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Geometry.Lie.Subgroup.CartanChart
public import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# Exponential coordinates on a closed matrix subgroup

Use the Cartan chart for the image of the subgroup in the units of a
finite-dimensional real algebra. The exponential map covers a neighborhood
of the identity. Conjugation acts linearly in these coordinates.
-/

public section

open Set Filter TopologicalSpace NormedSpace TauCeti.Lie
open scoped Topology Manifold ContDiff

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
  · obtain ⟨U, hu, ht⟩ :=
      exists_mem_nhds_one_iff_exists_mem_lieSubalgebraOfSubgroup_and_lieExp_eq_of_isClosed
        (I := 𝓘(ℝ, E)) hk
    have he : (fun g : H ↦ ρ (g : G)) ⁻¹' U ∈ 𝓝 (1 : H) := by
      apply (hρ.continuous.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds
      simpa using hu
    refine mem_of_superset he fun g hg ↦ ?_
    obtain ⟨X, hx, hX⟩ := (ht (ρ g) hg).mp (Subgroup.mem_map.mpr ⟨g, g.property, rfl⟩)
    have hv : unitsLieAlgebraLieEquiv X ∈ linearTangent ρ H := by
      apply Subgroup.mem_linearLieSubalgebra.mpr
      rwa [LieEquiv.symm_apply_apply]
    refine ⟨⟨_, hv⟩, Subtype.ext (hρ.injective ?_)⟩
    rw [hφ]
    simp only [unitsLieAlgebraLieEquiv_apply]
    rwa [lieExp_eq_expUnit] at hX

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
