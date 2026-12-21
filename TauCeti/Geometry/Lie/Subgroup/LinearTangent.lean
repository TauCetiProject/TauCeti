/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tangent spaces of closed subgroups in a linear representation

Use the algebra of the representation as the common ambient space.
For a closed subgroup and a closed embedding, tangent vectors are exactly
the generators of exponential lines in the image of the subgroup.
The map `TauCeti.linearExp` lifts the exponential to the group. On tangent
vectors the lift lies in the subgroup and maps back to the given exponential.
-/

public section

open Set Module Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R]

/-- The tangent space at the identity of a subgroup in a linear representation. -/
noncomputable def linearTangent (ρ : G →* Rˣ) (H : Subgroup G) : Submodule ℝ R :=
  (H.map ρ).linearLieSubalgebra.toSubmodule

variable {ρ : G →* Rˣ} {H K : Subgroup G} {z : R}

theorem linearTangent_def (ρ : G →* Rˣ) (H : Subgroup G) :
    linearTangent ρ H = (H.map ρ).linearLieSubalgebra.toSubmodule := (rfl)

/-- Tangent vectors are the elements of the linear Lie subalgebra of the image. -/
theorem mem_linearTangent_iff_mem_linearLieSubalgebra :
    z ∈ linearTangent ρ H ↔ z ∈ (H.map ρ).linearLieSubalgebra := by
  rw [linearTangent_def, LieSubalgebra.mem_toSubmodule]

/-- Inclusion of subgroups gives inclusion of tangent spaces. -/
theorem linearTangent_mono (ρ : G →* Rˣ) (h : H ≤ K) :
    linearTangent ρ H ≤ linearTangent ρ K :=
  Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono h)

variable [TopologicalSpace G] (hρ : IsClosedEmbedding ρ)

include hρ

/-- For closed subgroups, an inclusion of tangent spaces gives inclusion
of the subgroups when the smaller subgroup is connected. -/
theorem _root_.Topology.IsClosedEmbedding.le_of_linearTangent_le
    (hH : IsClosed (H : Set G)) [ConnectedSpace H]
    (hK : IsClosed (K : Set G)) (h : linearTangent ρ H ≤ linearTangent ρ K) : H ≤ K := by
  have hc : IsConnected (H : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  exact (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
    (Subgroup.le_of_linearLieSubalgebra_le (hρ.isClosedMap _ hH)
      (hc.image ρ hρ.continuous.continuousOn).isPreconnected (hρ.isClosedMap _ hK)
      (fun _ hz ↦ mem_linearTangent_iff_mem_linearLieSubalgebra.mp
        (h (mem_linearTangent_iff_mem_linearLieSubalgebra.mpr hz))))

/-- Two nested connected closed subgroups of the same dimension coincide. -/
theorem _root_.Topology.IsClosedEmbedding.eq_of_le_of_finrank_linearTangent_le
    (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) [ConnectedSpace K] (h : H ≤ K)
    (hd : finrank ℝ (linearTangent ρ K) ≤ finrank ℝ (linearTangent ρ H)) : H = K := by
  have he := Submodule.eq_of_le_of_finrank_le (linearTangent_mono ρ h) hd
  exact le_antisymm h (hρ.le_of_linearTangent_le hK hH he.ge)

/-- A vector is tangent to a closed subgroup if and only if the whole
exponential line belongs to the image of the subgroup. -/
theorem mem_linearTangent_iff (hH : IsClosed (H : Set G)) :
    z ∈ linearTangent ρ H ↔ ∀ t : ℝ, TauCeti.expUnit (t • z) ∈ H.map ρ :=
  (Subgroup.mem_linearLieSubalgebra_iff (hρ.isClosedMap _ hH)).trans
    Subgroup.mem_linearLieAlgebra_iff

end Subgroup

open Filter NormedSpace

namespace Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

/-- Logarithms of subgroup elements near one belong to the tangent space
in the chosen representation. -/
theorem eventually_log_mem_linearTangent {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∀ᶠ u : H in 𝓝 1, log (ρ u.val).val ∈ linearTangent ρ H := by
  let f (u : H) : H.map ρ := ⟨ρ u.val, u.val, u.property, rfl⟩
  have hc : Continuous f := (hρ.continuous.comp continuous_subtypeVal).subtype_mk _
  have ht := hc.tendsto 1
  have hf : f 1 = 1 := by
    apply Subtype.ext
    simp [f]
  rw [hf] at ht
  have hk : IsClosed (H.map ρ : Set Rˣ) := hρ.isClosedMap _ hH
  filter_upwards [ht.eventually (eventually_log_mem_linearLieAlgebra_of_isClosed hk)] with u hu
  exact mem_linearTangent_iff_mem_linearLieSubalgebra.mpr
    ((Subgroup.mem_linearLieSubalgebra_iff hk).mpr hu)

end Subgroup

open Subgroup

namespace TauCeti

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]

section

variable [CompleteSpace R]

/-- The exponential in a linear representation. Only values on
tangent vectors to the group are used. -/
noncomputable def linearExp (ρ : G →* Rˣ) (v : R) : G :=
  Function.invFun ρ (TauCeti.expUnit v)

/-- The lifted exponential uses the chosen inverse of the representation. -/
theorem linearExp_def (ρ : G →* Rˣ) (v : R) :
    linearExp ρ v = Function.invFun ρ (TauCeti.expUnit v) := (rfl)

variable {ρ : G →* Rˣ} {v : R}

/-- A group element with image `expUnit v` is the lift of that exponential. -/
theorem linearExp_eq_of_map_eq_expUnit (hρ : Function.Injective ρ) {g : G}
    (he : ρ g = TauCeti.expUnit v) :
    linearExp ρ v = g := by
  rw [linearExp_def, ← he, Function.leftInverse_invFun hρ g]

@[simp] theorem linearExp_zero (hρ : Function.Injective ρ) : linearExp ρ 0 = 1 :=
  linearExp_eq_of_map_eq_expUnit hρ (by simp)

variable [TopologicalSpace G]

/-- Small exponentials in a linear representation lie in any prescribed
identity neighborhood. -/
theorem eventually_forall_mem_of_map_eq_expUnit (hρ : IsInducing ρ) {V : Set G}
    (hv : V ∈ 𝓝 1) :
    ∀ᶠ v : R in 𝓝 0, ∀ g : G, ρ g = TauCeti.expUnit v → g ∈ V := by
  obtain ⟨U, hu, huv⟩ := hρ.nhds_eq_comap 1 ▸ hv
  have ht := (TauCeti.continuous_expUnit (R := R)).tendsto 0
  rw [map_one] at hu
  rw [TauCeti.expUnit_zero] at ht
  filter_upwards [ht hu] with v hh
  intro g hg
  apply huv
  rwa [Set.mem_preimage, hg]

end

variable [FiniteDimensional ℝ R]

variable {ρ : G →* Rˣ} {H : Subgroup G} {v : R}
  [TopologicalSpace G] (hρ : IsClosedEmbedding ρ)

include hρ in
private theorem linearExp_mem_and_map (hH : IsClosed (H : Set G)) (hv : v ∈ linearTangent ρ H) :
    linearExp ρ v ∈ H ∧ ρ (linearExp ρ v) = TauCeti.expUnit v := by
  obtain ⟨g, hg, he⟩ := (mem_linearTangent_iff hρ hH).mp hv 1
  rw [one_smul] at he
  rw [linearExp_eq_of_map_eq_expUnit hρ.injective he]
  exact ⟨hg, he⟩

include hρ in
/-- A tangent vector exponentiates to an element of the closed subgroup. -/
theorem linearExp_mem (hH : IsClosed (H : Set G)) (hv : v ∈ linearTangent ρ H) :
    linearExp ρ v ∈ H :=
  (linearExp_mem_and_map hρ hH hv).1

include hρ in
/-- The representation sends the lifted exponential to the exponential of the vector. -/
theorem map_linearExp (hH : IsClosed (H : Set G)) (hv : v ∈ linearTangent ρ H) :
    ρ (linearExp ρ v) = TauCeti.expUnit v :=
  (linearExp_mem_and_map hρ hH hv).2

end TauCeti
