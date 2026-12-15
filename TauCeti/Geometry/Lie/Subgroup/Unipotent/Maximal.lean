/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
import Mathlib.Order.Minimal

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

/-- A maximal closed connected unipotent subgroup of `L`. -/
structure MaximalUnipotent (ρ : G →* Rˣ) (L V : Subgroup G) : Prop where
  /-- The subgroup lies in `L`. -/
  le : V ≤ L
  /-- The subgroup is closed. -/
  closed : IsClosed (V : Set G)
  /-- The subgroup is connected. -/
  connected : ConnectedSpace V
  /-- Every element has unipotent image. -/
  unipotent : ∀ u ∈ V, IsNilpotent ((ρ u).val - 1)
  /-- No larger subgroup in `L` has these properties. -/
  maximal : ∀ W : Subgroup G, V ≤ W → W ≤ L → IsClosed (W : Set G) →
    ConnectedSpace W → (∀ u ∈ W, IsNilpotent ((ρ u).val - 1)) → W ≤ V

/-- Every closed connected unipotent subgroup of `L` lies in a maximal one. -/
theorem exists_maximalUnipotent {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {ρ : G →* Aˣ} [ConnectedSpace U]
    (hρ : IsClosedEmbedding ρ) (hUL : U ≤ L)
    (hU : IsClosed (U : Set G)) (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) :
    ∃ V, U ≤ V ∧ MaximalUnipotent ρ L V := by
  let S := {W : Subgroup G | U ≤ W ∧ W ≤ L ∧ IsClosed (W : Set G) ∧ ConnectedSpace W ∧
    ∀ u ∈ W, IsNilpotent ((ρ u).val - 1)}
  have hu : U ∈ S := ⟨le_rfl, hUL, hU, inferInstance, hn⟩
  obtain ⟨V, ⟨huv, hvl, hc, ho, hv⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (· ∈ S) (fun W ↦ (W.map ρ).linearLieSubalgebra) ⟨U, hu⟩
  refine ⟨V, huv, hvl, hc, ho, hv, ?_⟩
  intro W hvw hwl hwc hwo hw
  have he := hmax (j := W) ⟨huv.trans hvw, hwl, hwc, hwo, hw⟩
    (Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono hvw))
  have hconn : IsConnected (W : Set G) := isConnected_iff_connectedSpace.mpr hwo
  apply (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
  exact Subgroup.le_of_linearLieSubalgebra_le (hρ.isClosedMap _ hwc)
    (hconn.image ρ hρ.continuous.continuousOn).isPreconnected (hρ.isClosedMap _ hc) he

/-- A closed embedding preserves maximality inside the image subgroup. -/
theorem MaximalUnipotent.map [TopologicalSpace R] (hv : MaximalUnipotent ρ L V)
    (hρ : IsClosedEmbedding ρ) :
    MaximalUnipotent (MonoidHom.id _) (L.map ρ) (V.map ρ) := by
  have hconn : IsConnected (V : Set G) := isConnected_iff_connectedSpace.mpr hv.connected
  refine ⟨Subgroup.map_mono hv.le, hρ.isClosedMap _ hv.closed,
    isConnected_iff_connectedSpace.mp (hconn.image ρ hρ.continuous.continuousOn), ?_, ?_⟩
  · rintro _ ⟨v, h, rfl⟩
    exact hv.unipotent v h
  intro W hvw hwl hwc hwo hw
  have he := Subgroup.map_comap_eq_self (hwl.trans (Subgroup.map_le_range ρ L))
  have hc : ConnectedSpace (W.comap ρ) := isConnected_iff_connectedSpace.mp
    ((isConnected_iff_connectedSpace.mpr hwo).preimage_of_isClosedMap
      hρ.injective hρ.isClosedMap (hwl.trans (Subgroup.map_le_range ρ L)))
  have hle : W.comap ρ ≤ L := (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
    (he.le.trans hwl)
  exact he.ge.trans (Subgroup.map_mono (hv.maximal _ (Subgroup.map_le_iff_le_comap.mp hvw)
    hle (hwc.preimage hρ.continuous) hc fun u hu ↦ hw (ρ u) hu))

end Subgroup
