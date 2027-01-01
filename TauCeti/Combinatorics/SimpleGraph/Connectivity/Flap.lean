/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Flaps of a vertex set

For a set `X` of vertices of a graph `G`, an *`X`-flap* is the vertex set of a connected component
of `G - X`, that is, the set of vertices of some `c : G.ComponentCompl X`. Flaps are the pieces that
a vertex separator leaves behind. As sets of vertices of `G`, rather than elements of the varying
types `G.ComponentCompl X`, the flaps of different sets `X` can be compared directly, and a function
can assign a flap to each set `X`.

## Main definitions

* `SimpleGraph.IsFlap`: a set of vertices is a flap of `X`.

## Main results

* `SimpleGraph.isFlap_iff_maximal`: the `X`-flaps are the maximal connected sets avoiding `X`.
* `SimpleGraph.natCard_connectedComponent_exists_eq_ncard_isFlap`: counting the components of the
  subgraph induced on `Xᶜ` that contain a vertex with a given property is counting `X`-flaps.
* `SimpleGraph.exists_isFlap_superset`: a connected set avoiding `X` lies in an `X`-flap.
* `SimpleGraph.IsFlap.exists_superset`: if `X ⊆ Y`, then every `Y`-flap lies in an `X`-flap.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  Section 1.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {X Y C D S : Set V}

/-- A set of vertices `C` is an `X`-flap of `G` when it is the vertex set of a connected component
of `G - X`. -/
def IsFlap (G : SimpleGraph V) (X C : Set V) : Prop :=
  ∃ c : G.ComponentCompl X, (c : Set V) = C

/-- The defining description of the `X`-flaps by the components outside `X`. -/
theorem isFlap_iff_exists_componentCompl :
    G.IsFlap X C ↔ ∃ c : G.ComponentCompl X, (c : Set V) = C :=
  .rfl

/-- The `X`-flaps are the images in `V` of the supports of the components of the subgraph induced
on the complement of `X`. -/
theorem isFlap_iff_exists_connectedComponent :
    G.IsFlap X C ↔ ∃ c : (G.induce Xᶜ).ConnectedComponent, Subtype.val '' c.supp = C := by
  have h (c : G.ComponentCompl X) : (c : Set V) = Subtype.val '' ConnectedComponent.supp c := by
    ext
    rw [ConnectedComponent.mem_image_val_supp_iff]
    exact ComponentCompl.mem_supp_iff
  simp only [isFlap_iff_exists_componentCompl, h]

/-- The components of the subgraph induced on `Xᶜ` that contain a vertex satisfying `p` are as many
as the `X`-flaps that contain such a vertex. On an infinite vertex type both numbers are `0` when
there are infinitely many, by the conventions of `Nat.card` and `Set.ncard`. -/
theorem natCard_connectedComponent_exists_eq_ncard_isFlap (p : V → Prop) :
    Nat.card {c : (G.induce Xᶜ).ConnectedComponent //
      ∃ x : ↥Xᶜ, (G.induce Xᶜ).connectedComponentMk x = c ∧ p x} =
      {C | G.IsFlap X C ∧ ∃ x ∈ C, p x}.ncard := by
  have hinj : Function.Injective fun c : (G.induce Xᶜ).ConnectedComponent ↦
      Subtype.val '' c.supp :=
    Subtype.val_injective.image_injective.comp ConnectedComponent.supp_injective
  refine (Nat.card_coe_set_eq {c : (G.induce Xᶜ).ConnectedComponent |
    ∃ x : ↥Xᶜ, (G.induce Xᶜ).connectedComponentMk x = c ∧ p x}).trans ?_
  rw [← ncard_image_of_injective _ hinj]
  congr 1
  ext C
  simp only [mem_image, mem_ofPred_eq, isFlap_iff_exists_connectedComponent]
  constructor
  · rintro ⟨_, ⟨x, rfl, hx⟩, rfl⟩
    exact ⟨⟨_, rfl⟩, x, mem_image_of_mem _ ((ConnectedComponent.mem_supp_iff _ _).mpr rfl), hx⟩
  · rintro ⟨⟨c, rfl⟩, _, ⟨x, hxc, rfl⟩, hx⟩
    exact ⟨c, ⟨x, (c.mem_supp_iff x).mp hxc, hx⟩, rfl⟩

/-- The `X`-flaps are the maximal connected sets of vertices avoiding `X`. -/
theorem isFlap_iff_maximal :
    G.IsFlap X C ↔ Maximal (fun S ↦ Disjoint X S ∧ (G.induce S).Connected) C := by
  have key (T : Set ↥Xᶜ) : (G.induce (Subtype.val '' T)).Connected ↔
      ((G.induce Xᶜ).induce T).Connected :=
    ((Embedding.induce Xᶜ).isoInduceImage T).connected_iff.symm
  have hdis (T : Set ↥Xᶜ) : Disjoint X (Subtype.val '' T) :=
    subset_compl_iff_disjoint_left.mp (Subtype.coe_image_subset _ _)
  rw [isFlap_iff_exists_connectedComponent]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨hc, hmax⟩ := c.maximal_connected_induce_supp
    refine ⟨⟨hdis _, (key _).mpr hc⟩, fun S ⟨hXS, hS⟩ hle ↦ ?_⟩
    obtain ⟨T, rfl⟩ : ∃ T : Set ↥Xᶜ, Subtype.val '' T = S :=
      Subtype.exists_set_subtype (fun S' ↦ S' = S) |>.mpr
        ⟨S, subset_compl_iff_disjoint_left.mpr hXS, rfl⟩
    exact image_mono (hmax ((key T).mp hS) ((image_subset_image_iff Subtype.val_injective).mp hle))
  · rintro ⟨⟨hXC, hC⟩, hmax⟩
    obtain ⟨T, rfl⟩ : ∃ T : Set ↥Xᶜ, Subtype.val '' T = C :=
      Subtype.exists_set_subtype (fun S' ↦ S' = C) |>.mpr
        ⟨C, subset_compl_iff_disjoint_left.mpr hXC, rfl⟩
    obtain ⟨c, hc⟩ := (ConnectedComponent.maximal_connected_induce_iff T).mp
      ⟨(key T).mp hC, fun S hS hle ↦ (image_subset_image_iff Subtype.val_injective).mp
        (hmax ⟨hdis S, (key S).mpr hS⟩ (image_mono hle))⟩
    exact ⟨c, by rw [hc]⟩

namespace IsFlap

/-- An `X`-flap avoids `X`. -/
theorem disjoint (hC : G.IsFlap X C) : Disjoint X C := by
  obtain ⟨c, rfl⟩ := hC
  exact c.disjoint_right

/-- A flap is connected. -/
theorem connected (hC : G.IsFlap X C) : (G.induce C).Connected :=
  (isFlap_iff_maximal.mp hC).prop.2

/-- A flap is nonempty. -/
theorem nonempty (hC : G.IsFlap X C) : C.Nonempty := by
  obtain ⟨c, rfl⟩ := hC
  exact c.nonempty

/-- An `X`-flap contains every connected set avoiding `X` that it meets. -/
theorem subset_of_connected (hC : G.IsFlap X C) (hS : (G.induce S).Connected)
    (hXS : Disjoint X S) (hCS : (C ∩ S).Nonempty) : S ⊆ C :=
  subset_union_right.trans <| (isFlap_iff_maximal.mp hC).le_of_ge
    ⟨disjoint_union_right.mpr ⟨hC.disjoint, hXS⟩,
      induce_union_connected hC.connected.preconnected hS.preconnected hCS⟩ subset_union_left

/-- A neighbour outside `X` of a vertex of an `X`-flap lies in the flap. -/
theorem mem_of_adj (hC : G.IsFlap X C) {u v : V} (hu : u ∈ C) (huv : G.Adj u v) (hv : v ∉ X) :
    v ∈ C := by
  obtain ⟨c, rfl⟩ := hC
  exact ComponentCompl.mem_of_adj u v hu hv huv

/-- Two `X`-flaps with a common vertex are equal. -/
theorem eq_of_inter_nonempty (hC : G.IsFlap X C) (hD : G.IsFlap X D) (h : (C ∩ D).Nonempty) :
    C = D := by
  obtain ⟨c, rfl⟩ := hC
  obtain ⟨d, rfl⟩ := hD
  rw [ComponentCompl.pairwise_disjoint.eq (not_disjoint_iff_nonempty_inter.mpr h)]

end IsFlap

/-- Every connected set avoiding `X` lies in an `X`-flap. -/
theorem exists_isFlap_superset (hS : (G.induce S).Connected) (hXS : Disjoint X S) :
    ∃ C, G.IsFlap X C ∧ S ⊆ C := by
  obtain ⟨v, hv⟩ := nonempty_coe_sort.mp hS.nonempty
  have hS' := subset_compl_iff_disjoint_left.mpr hXS
  refine ⟨_, ⟨G.componentComplMk (hS' hv), rfl⟩, fun u hu ↦
    ⟨hS' hu, ConnectedComponent.sound ?_⟩⟩
  exact (hS.preconnected ⟨u, hu⟩ ⟨v, hv⟩).map (G.induceHomOfLE hS').toHom

/-- If `X ⊆ Y`, then every `Y`-flap lies in an `X`-flap. -/
theorem IsFlap.exists_superset (hC : G.IsFlap Y C) (hXY : X ⊆ Y) : ∃ D, G.IsFlap X D ∧ C ⊆ D := by
  obtain ⟨c, rfl⟩ := hC
  exact ⟨_, ⟨c.hom hXY, rfl⟩, c.subset_hom hXY⟩

/-- Deleting all vertices leaves no flap. -/
@[simp]
theorem not_isFlap_univ : ¬G.IsFlap univ C := fun h ↦
  h.nonempty.ne_empty (univ_disjoint.mp h.disjoint)

end SimpleGraph
