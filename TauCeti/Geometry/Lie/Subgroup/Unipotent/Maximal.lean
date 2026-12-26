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

Let `ρ` represent a group `G` in the units of a real normed algebra. Unipotence
means that each image under `ρ` is unipotent. For the existence theorem, `ρ`
is a closed embedding and the algebra is finite-dimensional. Then strict inclusion
of closed connected subgroups induces strict inclusion of the Lie algebras of
their images. The dimension bounds the length of any such chain.

`Subgroup.exists_maximalUnipotent` extends a closed connected unipotent subgroup
to a maximal one inside `L`, even if `L` is not closed.
`Subgroup.MaximalUnipotent.map` carries maximality to the image subgroup.
-/

public section

open Topology Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {R G : Type*} [Ring R] [Group G] [TopologicalSpace G]
  {ρ : G →* Rˣ} {L U V : Subgroup G}

/-- A closed connected subgroup of `L` whose elements have unipotent image. -/
structure IsClosedConnectedUnipotent (V : Subgroup G) (ρ : G →* Rˣ) (L : Subgroup G) : Prop where
  /-- The subgroup lies in `L`. -/
  le : V ≤ L
  /-- The subgroup is closed. -/
  closed : IsClosed (V : Set G)
  /-- The subgroup is connected. -/
  connected : ConnectedSpace V
  /-- Every element has unipotent image. -/
  unipotent : ∀ u ∈ V, IsNilpotent ((ρ u).val - 1)

/-- A maximal closed connected unipotent subgroup of `L`. -/
abbrev MaximalUnipotent (V : Subgroup G) (ρ : G →* Rˣ) (L : Subgroup G) : Prop :=
  Maximal (fun W : Subgroup G ↦ W.IsClosedConnectedUnipotent ρ L) V

/-- If `ρ` is a closed embedding into the units of a finite-dimensional real normed
algebra, every closed connected `ρ`-unipotent subgroup of `L` lies in a maximal one. -/
theorem exists_maximalUnipotent {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {ρ : G →* Aˣ} (U : Subgroup G) [ConnectedSpace U]
    (hρ : IsClosedEmbedding ρ) (hUL : U ≤ L)
    (hU : IsClosed (U : Set G)) (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) :
    ∃ V : Subgroup G, U ≤ V ∧ V.MaximalUnipotent ρ L := by
  let S := {W : Subgroup G | U ≤ W ∧ W.IsClosedConnectedUnipotent ρ L}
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
    (hconn.image ρ hρ.continuous.continuousOn).isPreconnected he

/-- A closed embedding takes a closed connected unipotent subgroup to one in the image. -/
theorem IsClosedConnectedUnipotent.map [TopologicalSpace R]
    (hv : V.IsClosedConnectedUnipotent ρ L) (hρ : IsClosedEmbedding ρ) :
    (V.map ρ).IsClosedConnectedUnipotent (MonoidHom.id _) (L.map ρ) := by
  have hc := isConnected_iff_connectedSpace.mpr hv.connected
  refine ⟨Subgroup.map_mono hv.le, hρ.isClosedMap _ hv.closed,
    isConnected_iff_connectedSpace.mp (hc.image ρ hρ.continuous.continuousOn), ?_⟩
  rintro _ ⟨v, h, rfl⟩
  exact hv.unipotent v h

/-- A closed connected unipotent subgroup of the image of `L` pulls back to one of `L`. -/
theorem IsClosedConnectedUnipotent.comap [TopologicalSpace R] {W : Subgroup Rˣ}
    (hw : W.IsClosedConnectedUnipotent (MonoidHom.id _) (L.map ρ)) (hρ : IsClosedEmbedding ρ) :
    (W.comap ρ).IsClosedConnectedUnipotent ρ L := by
  have hr := hw.le.trans (Subgroup.map_le_range ρ L)
  have hc : ConnectedSpace (W.comap ρ) := isConnected_iff_connectedSpace.mp
    ((isConnected_iff_connectedSpace.mpr hw.connected).preimage_of_isClosedMap
      hρ.injective hρ.isClosedMap hr)
  have hle : W.comap ρ ≤ L := (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
    ((Subgroup.map_comap_eq_self hr).le.trans hw.le)
  exact ⟨hle, hw.closed.preimage hρ.continuous, hc, fun u hu ↦ hw.unipotent (ρ u) hu⟩

/-- A closed embedding preserves maximality inside the image subgroup. -/
theorem MaximalUnipotent.map [TopologicalSpace R] (hv : V.MaximalUnipotent ρ L)
    (hρ : IsClosedEmbedding ρ) :
    (V.map ρ).MaximalUnipotent (MonoidHom.id _) (L.map ρ) := by
  refine ⟨(Maximal.prop hv).map hρ, ?_⟩
  intro W hw hvw
  have he := Subgroup.map_comap_eq_self (hw.le.trans (Subgroup.map_le_range ρ L))
  exact he.ge.trans (Subgroup.map_mono (Maximal.le_of_ge hv (hw.comap hρ)
    (Subgroup.map_le_iff_le_comap.mp hvw)))

end Subgroup
