/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Tangent spaces of subgroups in a linear representation

Use the algebra of the representation as the common ambient space.
For every subgroup and every representation, tangent vectors are exactly
the generators of exponential lines in the image of the subgroup
(`Subgroup.mem_linearTangent_iff`). For a closed subgroup and a closed embedding, logarithms of
elements near one are tangent (`Subgroup.eventually_log_mem_linearTangent`).
For a closed embedding, a closed connected subgroup lies in any subgroup whose tangent
space contains its own (`Topology.IsClosedEmbedding.le_of_linearTangent_le`).
Nested subgroups with tangent spaces of equal dimension coincide if the larger subgroup
is closed and connected (`Topology.IsClosedEmbedding.eq_of_le_of_finrank_linearTangent_le`).

The map `TauCeti.linearExp` lifts the exponential of a tangent vector to the group.
An injective representation ensures that the lift lies in the subgroup.
If the representation induces the topology, the lift is continuous on tangent vectors.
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

/-- A vector is tangent to a subgroup if and only if the whole exponential line belongs to the
image of the subgroup. -/
theorem mem_linearTangent_iff :
    z ∈ linearTangent ρ H ↔ ∀ t : ℝ, TauCeti.expUnit (t • z) ∈ H.map ρ :=
  Subgroup.mem_linearLieSubalgebra_iff.trans
    Subgroup.mem_linearLieAlgebra_iff

variable [TopologicalSpace G] (hρ : IsClosedEmbedding ρ)

include hρ

open Filter in
/-- If the tangent space of a closed subgroup `H` lies in that of `K`, then every element
of `H` sufficiently close to the identity belongs to `K`. -/
theorem _root_.Topology.IsClosedEmbedding.eventually_mem_of_linearTangent_le
    (hH : IsClosed (H : Set G)) (h : linearTangent ρ H ≤ linearTangent ρ K) :
    ∀ᶠ g in 𝓝 (1 : G), g ∈ H → g ∈ K := by
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  apply (eventually_nhdsWithin_iff (s := (H : Set G)) (p := fun g ↦ g ∈ K)).mp
  apply (eventually_nhds_subtype_iff (H : Set G) (1 : H) (fun g ↦ g ∈ K)).mp
  have hf : Continuous (ρ.subgroupMap H) :=
    hρ.continuous.subgroupHom (MonoidHom.subgroupMap_apply_coe ρ H)
  have ht := hf.tendsto' 1 1 (map_one (ρ.subgroupMap H))
  filter_upwards [ht.eventually ((H.map ρ).eventually_exists_expUnit_of_isClosed
    (hρ.isClosedMap _ hH))] with g hg
  obtain ⟨x, hx, he⟩ := hg
  have hx' : x ∈ linearTangent ρ H := mem_linearTangent_iff.mpr (mem_linearLieAlgebra_iff.mp hx)
  have hm := mem_linearTangent_iff.mp (h hx') 1
  rw [one_smul, he, MonoidHom.subgroupMap_apply_coe] at hm
  exact (mem_map_iff_mem hρ.injective).mp hm

/-- If a closed connected subgroup has its tangent space in that of a second subgroup,
then the first subgroup is contained in the second. -/
theorem _root_.Topology.IsClosedEmbedding.le_of_linearTangent_le
    (hH : IsClosed (H : Set G)) [ConnectedSpace H]
    (h : linearTangent ρ H ≤ linearTangent ρ K) : H ≤ K := by
  have hc : IsConnected (H : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  exact (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
    (Subgroup.le_of_linearLieSubalgebra_le (hρ.isClosedMap _ hH)
      (hc.image ρ hρ.continuous.continuousOn).isPreconnected
      (fun _ hz ↦ mem_linearTangent_iff_mem_linearLieSubalgebra.mp
        (h (mem_linearTangent_iff_mem_linearLieSubalgebra.mpr hz))))

/-- Suppose `H ≤ K` and `K` is closed and connected. If the dimension of the tangent space
of `K` is at most that of `H`, then `H = K`. -/
theorem _root_.Topology.IsClosedEmbedding.eq_of_le_of_finrank_linearTangent_le
    (hK : IsClosed (K : Set G)) [ConnectedSpace K] (h : H ≤ K)
    (hd : finrank ℝ (linearTangent ρ K) ≤ finrank ℝ (linearTangent ρ H)) : H = K := by
  have he := Submodule.eq_of_le_of_finrank_le (linearTangent_mono ρ h) hd
  exact le_antisymm h (hρ.le_of_linearTangent_le hK he.ge)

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
    (Subgroup.mem_linearLieSubalgebra_iff.mpr hu)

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

variable {ρ : G →* Rˣ} {H : Subgroup G} {v : R} (hρ : Function.Injective ρ)

/-- The representation sends the lift of a tangent vector to its exponential. -/
theorem map_linearExp (hv : v ∈ linearTangent ρ H) :
    ρ (linearExp ρ v) = TauCeti.expUnit v := by
  rw [linearExp_def]
  apply Function.invFun_eq
  exact MonoidHom.mem_range.mp (Subgroup.map_le_range ρ H
    (Subgroup.expUnit_mem_of_mem_linearLieAlgebra
      (mem_linearLieAlgebra_iff.mpr (mem_linearTangent_iff.mp hv))))

include hρ in
/-- For an injective representation, a tangent vector exponentiates to an element of the
subgroup. -/
theorem linearExp_mem (hv : v ∈ linearTangent ρ H) :
    linearExp ρ v ∈ H := by
  obtain ⟨g, hg, he⟩ := Subgroup.expUnit_mem_of_mem_linearLieAlgebra (G := H.map ρ) (x := v)
    (mem_linearLieAlgebra_iff.mpr (mem_linearTangent_iff.mp hv))
  rwa [linearExp_eq_of_map_eq_expUnit hρ he]

include hρ in
/-- The lifted exponential sends the negative of a tangent vector to the inverse. -/
theorem linearExp_neg (hv : v ∈ linearTangent ρ H) :
    linearExp ρ (-v) = (linearExp ρ v)⁻¹ := by
  apply hρ
  rw [map_inv, map_linearExp ((linearTangent ρ H).neg_mem hv), map_linearExp hv,
    TauCeti.expUnit_neg]

/-- For a representation that induces the topology, the exponential lift
preserves limits of families that are eventually tangent to a fixed subgroup. -/
theorem _root_.Topology.IsInducing.tendsto_linearExp [TopologicalSpace G] (hρ : IsInducing ρ)
    {ι : Type*} {l : Filter ι} {f : ι → R} {b : R} (ht : Tendsto f l (𝓝 b))
    (hm : ∀ᶠ i in l, f i ∈ linearTangent ρ H) :
    Tendsto (fun i ↦ linearExp ρ (f i)) l (𝓝 (linearExp ρ b)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hb := (linearTangent ρ H).isClosed_of_finiteDimensional.mem_of_tendsto ht hm
  rw [hρ.tendsto_nhds_iff, map_linearExp hb]
  refine ((TauCeti.continuous_expUnit.tendsto _).comp ht).congr' ?_
  filter_upwards [hm] with i hi
  exact (map_linearExp hi).symm

/-- The lifted exponential is continuous on any continuous family of tangent vectors
of a subgroup if the representation induces the topology. -/
theorem _root_.Topology.IsInducing.continuous_linearExp [TopologicalSpace G] (he : IsInducing ρ)
    {Z : Type*} [TopologicalSpace Z]
    {f : Z → R} (hf : Continuous f) (hm : ∀ z, f z ∈ linearTangent ρ H) :
    Continuous (fun z ↦ linearExp ρ (f z)) :=
  continuous_iff_continuousAt.mpr fun z ↦
    he.tendsto_linearExp (hf.tendsto z) (Eventually.of_forall hm)

end TauCeti
