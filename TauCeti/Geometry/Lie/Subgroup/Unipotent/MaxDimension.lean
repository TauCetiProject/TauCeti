/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unipotent.Maximal

/-!
# Connected unipotent subgroups of maximum Lie dimension

In the units of a finite-dimensional real normed algebra, the Lie dimension of
a subgroup is bounded by the dimension of the algebra. Among the closed connected
unipotent subgroups of any subgroup, one attains the largest dimension.
Strict inclusion increases the dimension, so this subgroup is maximal for inclusion.
-/

public section

open Set Module Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H V : Subgroup Aˣ}

/-- A closed connected unipotent subgroup of largest Lie dimension in `H`. -/
structure MaximumUnipotent (H V : Subgroup Aˣ) : Prop extends
    V.IsClosedConnectedUnipotent (MonoidHom.id _) H where
  /-- The Lie dimension bounds that of every other candidate. -/
  maximum : ∀ W : Subgroup Aˣ, W.IsClosedConnectedUnipotent (MonoidHom.id _) H →
    finrank ℝ W.linearLieSubalgebra.toSubmodule ≤ finrank ℝ V.linearLieSubalgebra.toSubmodule

/-- A subgroup of largest Lie dimension exists even if `H` is not closed. -/
theorem exists_maximumUnipotent (H : Subgroup Aˣ) :
    ∃ V, MaximumUnipotent H V := by
  let S := {W : Subgroup Aˣ | W.IsClosedConnectedUnipotent (MonoidHom.id _) H}
  have hb : ⊥ ∈ S := ⟨bot_le, by simp, inferInstance, by simp⟩
  let d := fun W : Subgroup Aˣ ↦ finrank ℝ W.linearLieSubalgebra.toSubmodule
  have hfin : (d '' S).Finite := by
    refine (Set.finite_Iic (finrank ℝ A)).subset ?_
    rintro _ ⟨W, -, rfl⟩
    exact W.linearLieSubalgebra.toSubmodule.finrank_le
  obtain ⟨_, ⟨V, hv, rfl⟩, hmax⟩ := Set.exists_max_image _ id hfin ⟨d ⊥, ⊥, hb, rfl⟩
  exact ⟨V, hv, fun W hw ↦ hmax _ ⟨W, hw, rfl⟩⟩

/-- A subgroup of maximum Lie dimension is maximal for inclusion. -/
theorem MaximumUnipotent.maximal (hv : MaximumUnipotent H V) :
    V.MaximalUnipotent (MonoidHom.id _) H := by
  refine ⟨hv.toIsClosedConnectedUnipotent, ?_⟩
  intro W hw hle
  have he : V.linearLieSubalgebra.toSubmodule = W.linearLieSubalgebra.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le (Subgroup.linearLieSubalgebra_mono hle) (hv.maximum W hw)
  exact Subgroup.le_of_linearLieSubalgebra_le hw.closed
    (isConnected_iff_connectedSpace.mpr hw.connected).isPreconnected he.ge

variable {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* Aˣ}

/-- Choose a maximum-dimensional subgroup in a closed representation
and pull it back to a maximal unipotent subgroup of the original group. -/
theorem exists_maximumUnipotent_of_isClosedEmbedding (hρ : IsClosedEmbedding ρ) :
    ∃ U : Subgroup G, U.MaximalUnipotent ρ ⊤ ∧ MaximumUnipotent ρ.range (U.map ρ) := by
  obtain ⟨V, hv⟩ := exists_maximumUnipotent ρ.range
  have he := Subgroup.map_comap_eq_self hv.le
  refine ⟨V.comap ρ, ?_, he.symm ▸ hv⟩
  have hc : ConnectedSpace (V.comap ρ) := by
    refine isConnected_iff_connectedSpace.mp ⟨⟨1, Subgroup.one_mem _⟩,
      hρ.isEmbedding.isInducing.isPreconnected_image.mp ?_⟩
    change IsPreconnected ((V.comap ρ).map ρ : Set Aˣ)
    rw [he]
    exact (isConnected_iff_connectedSpace.mpr hv.connected).isPreconnected
  refine ⟨⟨le_top, hv.closed.preimage hρ.continuous, hc,
    fun u hu ↦ hv.unipotent (ρ u) hu⟩, ?_⟩
  rintro W ⟨-, hw', hconn, hn⟩ hw
  have hconn' : IsConnected (W : Set G) := isConnected_iff_connectedSpace.mpr hconn
  apply Subgroup.map_le_iff_le_comap.mp
  refine Maximal.le_of_ge hv.maximal
    ⟨Subgroup.map_le_range ρ W, hρ.isClosedMap _ hw',
    isConnected_iff_connectedSpace.mp
      (hconn'.image ρ hρ.continuous.continuousOn), ?_⟩ (he.ge.trans (Subgroup.map_mono hw))
  rintro _ ⟨u, hu, rfl⟩
  exact hn u hu

end Subgroup
