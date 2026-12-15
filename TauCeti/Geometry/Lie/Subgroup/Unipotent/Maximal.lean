/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import Mathlib.Order.Minimal

/-!
# Maximal connected unipotent subgroups

In the unit group of a finite-dimensional real normed algebra, a strict inclusion
of closed connected subgroups gives a strict inclusion of Lie algebras.
Finite dimension bounds the length of such a chain. Hence every closed connected
unipotent subgroup of a subgroup `L` lies in a maximal one, even if `L` is not closed.
-/

public section

open Topology Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {R G : Type*} [Ring R] [Group G] [TopologicalSpace G]
  {ρ : G →* Rˣ} {L U V : Subgroup G}

/-- A closed connected subgroup of `L` whose elements have unipotent image. -/
structure IsClosedConnectedUnipotent (ρ : G →* Rˣ) (L V : Subgroup G) : Prop where
  /-- The subgroup lies in `L`. -/
  le : V ≤ L
  /-- The subgroup is closed. -/
  closed : IsClosed (V : Set G)
  /-- The subgroup is connected. -/
  connected : ConnectedSpace V
  /-- Every element has unipotent image. -/
  unipotent : ∀ u ∈ V, IsNilpotent ((ρ u).val - 1)

/-- A maximal closed connected unipotent subgroup of `L`. -/
def MaximalUnipotent (ρ : G →* Rˣ) (L V : Subgroup G) : Prop :=
  Maximal (IsClosedConnectedUnipotent ρ L) V

/-- The maximality criterion in terms of the order on subgroups. -/
theorem maximalUnipotent_iff :
    MaximalUnipotent ρ L V ↔ Maximal (IsClosedConnectedUnipotent ρ L) V :=
  Iff.rfl

/-- Every closed connected unipotent subgroup of `L` lies in a maximal one. -/
theorem exists_maximalUnipotent {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {ρ : G →* Aˣ} (U : Subgroup G) [ConnectedSpace U]
    (hρ : IsClosedEmbedding ρ) (hUL : U ≤ L)
    (hU : IsClosed (U : Set G)) (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) :
    ∃ V, U ≤ V ∧ MaximalUnipotent ρ L V := by
  let S := {W : Subgroup G | U ≤ W ∧ IsClosedConnectedUnipotent ρ L W}
  have hu : U ∈ S := ⟨le_rfl, hUL, hU, inferInstance, hn⟩
  obtain ⟨V, ⟨huv, hv⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (· ∈ S) (fun W ↦ (W.map ρ).linearLieSubalgebra) ⟨U, hu⟩
  refine ⟨V, huv, hv, ?_⟩
  intro W hw hvw
  have he := hmax (j := W) ⟨huv.trans hvw, hw⟩
    (Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono hvw))
  have hconn : IsConnected (W : Set G) := isConnected_iff_connectedSpace.mpr hw.connected
  apply (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
  exact Subgroup.le_of_linearLieSubalgebra_le (hρ.isClosedMap _ hw.closed)
    (hconn.image ρ hρ.continuous.continuousOn).isPreconnected (hρ.isClosedMap _ hv.closed) he

/-- A closed embedding preserves maximality inside the image subgroup. -/
theorem MaximalUnipotent.map [TopologicalSpace R] (hv : MaximalUnipotent ρ L V)
    (hρ : IsClosedEmbedding ρ) :
    MaximalUnipotent (MonoidHom.id _) (L.map ρ) (V.map ρ) := by
  have hp := Maximal.prop hv
  have hconn : IsConnected (V : Set G) := isConnected_iff_connectedSpace.mpr hp.connected
  refine ⟨⟨Subgroup.map_mono hp.le, hρ.isClosedMap _ hp.closed,
    isConnected_iff_connectedSpace.mp (hconn.image ρ hρ.continuous.continuousOn), ?_⟩, ?_⟩
  · rintro _ ⟨v, h, rfl⟩
    exact hp.unipotent v h
  rintro W ⟨hwl, hwc, hwo, hw⟩ hvw
  have he := Subgroup.map_comap_eq_self (hwl.trans (Subgroup.map_le_range ρ L))
  have hc : ConnectedSpace (W.comap ρ) := isConnected_iff_connectedSpace.mp
    ((isConnected_iff_connectedSpace.mpr hwo).preimage_of_isClosedMap
      hρ.injective hρ.isClosedMap (hwl.trans (Subgroup.map_le_range ρ L)))
  have hle : W.comap ρ ≤ L := (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
    (he.le.trans hwl)
  refine he.ge.trans (Subgroup.map_mono (Maximal.le_of_ge hv ?_
    (Subgroup.map_le_iff_le_comap.mp hvw)))
  exact ⟨hle, hwc.preimage hρ.continuous, hc, fun u hu ↦ hw (ρ u) hu⟩

end Subgroup
