/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.Geometry.Lie.Subgroup.Units
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Group.Conjugacy
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Tangent spaces of closed subgroups in a linear representation

Use the algebra of the representation as the common ambient space.
Tangent vectors are exactly the generators of exponential lines in the
subgroup. Conjugation acts linearly in these coordinates.
-/

@[expose] public section

open Set Module Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R]

/-- The tangent space at the identity of a subgroup in a linear representation. -/
noncomputable abbrev linearTangent (ρ : G →* Rˣ) (H : Subgroup G) : Submodule ℝ R :=
  (H.map ρ).linearLieSubalgebra.toSubmodule

variable {ρ : G →* Rˣ} {H K : Subgroup G} {z : R}

/-- Inclusion of subgroups gives inclusion of tangent spaces. -/
theorem linearTangent_mono (ρ : G →* Rˣ) (h : H ≤ K) :
    linearTangent ρ H ≤ linearTangent ρ K :=
  Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono h)

variable [TopologicalSpace G] (hρ : IsClosedEmbedding ρ)

include hρ

/-- A vector is tangent to a closed subgroup if and only if the whole
exponential line belongs to the image of the subgroup. -/
theorem mem_linearTangent_iff (hH : IsClosed (H : Set G)) :
    z ∈ linearTangent ρ H ↔ ∀ t : ℝ, TauCeti.expUnit (t • z) ∈ H.map ρ :=
  (Subgroup.mem_linearLieSubalgebra_iff (hρ.isClosedMap _ hH)).trans
    Subgroup.mem_linearLieAlgebra_iff

/-- For closed subgroups, an inclusion of tangent spaces gives inclusion
of the subgroups when the smaller subgroup is connected. -/
theorem le_of_linearTangent_le (hH : IsClosed (H : Set G)) [ConnectedSpace H]
    (hK : IsClosed (K : Set G)) (h : linearTangent ρ H ≤ linearTangent ρ K) : H ≤ K := by
  have hc : IsConnected (H : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  exact (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
    (Subgroup.le_of_linearLieSubalgebra_le (hρ.isClosedMap _ hH)
      (hc.image ρ hρ.continuous.continuousOn).isPreconnected (hρ.isClosedMap _ hK) h)

/-- Two nested connected closed subgroups of the same dimension coincide. -/
theorem eq_of_linearTangent_finrank_le (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) [ConnectedSpace K] (h : H ≤ K)
    (hd : finrank ℝ (linearTangent ρ K) ≤ finrank ℝ (linearTangent ρ H)) : H = K := by
  have he := Submodule.eq_of_le_of_finrank_le (linearTangent_mono ρ h) hd
  exact le_antisymm h (le_of_linearTangent_le hρ hK hH he.ge)

/-- A conjugation taking one closed subgroup into another maps their
tangent spaces into one another. -/
theorem conjLinear_mem_linearTangent (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (g : G) (h : ∀ a ∈ H, g * a * g⁻¹ ∈ K) (hz : z ∈ linearTangent ρ H) :
    Units.conjLinear ℝ (ρ g) z ∈ linearTangent ρ K := by
  rw [mem_linearTangent_iff hρ hH] at hz
  rw [mem_linearTangent_iff hρ hK]
  intro t
  obtain ⟨a, ha, he⟩ := hz t
  refine ⟨g * a * g⁻¹, h a ha, ?_⟩
  rw [map_mul, map_mul, map_inv, he, ← map_smul, Units.conjLinear_apply]
  exact (TauCeti.expUnit_units_conj (ρ g) _).symm

omit hρ [TopologicalSpace G] [FiniteDimensional ℝ R] in
/-- Conjugation by a unit is injective. -/
theorem conjLinear_injective (a : Rˣ) : Function.Injective (Units.conjLinear ℝ a) := by
  apply Function.LeftInverse.injective (g := Units.conjLinear ℝ a⁻¹)
  intro x
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
  rfl

variable [IsTopologicalGroup G]

/-- The tangent of a conjugate subgroup is the image under the linear
conjugation map. -/
theorem linearTangent_map_conj (hH : IsClosed (H : Set G)) (g : G) :
    linearTangent ρ (H.map (MulAut.conj g).toMonoidHom) =
      (linearTangent ρ H).map (Units.conjLinear ℝ (ρ g)) := by
  apply le_antisymm
  · intro x hx
    refine ⟨Units.conjLinear ℝ (ρ g⁻¹) x, ?_, ?_⟩
    · apply conjLinear_mem_linearTangent hρ (isClosed_map_conj hH g) hH _ _ hx
      intro a ha
      rw [inv_inv]
      exact Subgroup.mem_map_equiv.mp ha
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    rfl
  rintro _ ⟨x, hx, rfl⟩
  exact conjLinear_mem_linearTangent hρ hH (isClosed_map_conj hH g) g
    (fun a ha ↦ ⟨a, ha, rfl⟩) hx

/-- Conjugation preserves the dimension of a closed subgroup. -/
theorem finrank_linearTangent_map_conj (hH : IsClosed (H : Set G)) (g : G) :
    finrank ℝ (linearTangent ρ (H.map (MulAut.conj g).toMonoidHom)) =
      finrank ℝ (linearTangent ρ H) := by
  rw [linearTangent_map_conj hρ hH g]
  exact (Submodule.equivMapOfInjective _ (conjLinear_injective _) _).finrank_eq.symm

omit hρ in
/-- For a countable stabilizer, containment of the orbit of a connected
closed subgroup in another closed subgroup orbit implies subgroup inclusion. -/
theorem le_of_orbit_subset {X : Type*} [MulAction G X] {x : X}
    [Countable (MulAction.stabilizer G x)] [LocallyCompactSpace G]
    (hH : IsClosed (H : Set G)) [ConnectedSpace H] (hK : IsClosed (K : Set G))
    (h : MulAction.orbit H x ⊆ MulAction.orbit K x) : H ≤ K := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  let A (γ : MulAction.stabilizer G x) := {a : H | a.val * γ.val ∈ K}
  have hc (γ) : IsClosed (A γ) :=
    hK.preimage (continuous_subtypeVal.mul continuous_const)
  have hu : ⋃ γ, A γ = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨b, hb⟩ := h (MulAction.mem_orbit x a)
    change b.val • x = a.val • x at hb
    have hγ : a.val⁻¹ * b.val ∈ MulAction.stabilizer G x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hb, inv_smul_smul]
    refine mem_iUnion.mpr ⟨⟨_, hγ⟩, ?_⟩
    change a.val * (a.val⁻¹ * b.val) ∈ K
    rw [mul_inv_cancel_left]
    exact b.property
  obtain ⟨γ, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  have h₁ : A γ ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp ha
  have h₂ : (K.subgroupOf H : Set H) ∈ 𝓝 1 := by
    have ht := (show Continuous (fun b : H ↦ b * a) by fun_prop).tendsto 1
    rw [one_mul] at ht
    have hnb : (fun b : H ↦ b * a) ⁻¹' A γ ∈ 𝓝 1 := ht h₁
    apply Filter.mem_of_superset hnb
    intro b hb
    have hm := K.mul_mem (show (b.val * a.val) * γ.val ∈ K from hb)
      (K.inv_mem (show a.val * γ.val ∈ K from (show a ∈ A γ from interior_subset ha)))
    change b.val ∈ K
    simpa [mul_assoc] using hm
  apply Subgroup.subgroupOf_eq_top.mp
  simpa using Subgroup.closure_eq_top_of_mem_nhds_one h₂

/-- For two nested orbits, a dimension bound in the opposite direction
suffices to identify the connected closed subgroups. -/
theorem eq_of_orbit_subset_of_finrank_le {X : Type*} [MulAction G X] {x : X}
    [Countable (MulAction.stabilizer G x)] [LocallyCompactSpace G]
    (hH : IsClosed (H : Set G)) [ConnectedSpace H]
    (hK : IsClosed (K : Set G)) [ConnectedSpace K]
    (h : MulAction.orbit H x ⊆ MulAction.orbit K x)
    (hd : finrank ℝ (linearTangent ρ K) ≤ finrank ℝ (linearTangent ρ H)) : H = K :=
  eq_of_linearTangent_finrank_le hρ hH hK (le_of_orbit_subset hH hK h) hd

end Subgroup
