/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flap

/-!
# Connected families of vertex sets and their quotient graphs

A finite family of pairwise disjoint connected vertex sets of a multigraph has a quotient graph,
the simple graph in which two members are adjacent when an edge joins them. It is the simple graph
obtained by contracting the members and discarding the other vertices. Loops and the multiplicity
of parallel edges play no role.

Deleting vertices from a finite set of vertices leaves such a family, the components of the rest.
They are the flaps of the deleted set in the underlying simple graph, regarded as sets of vertices
of the multigraph.

## Main definitions

* `Graph.IsConnectedFamily`: a finite set of pairwise disjoint connected vertex sets.
* `Graph.quotientGraph`: the simple graph on the members of a family.

## Main results

* `Graph.IsConnectedFamily.mono`: a connected family of a subgraph is a connected family of the
  whole multigraph.
* `Graph.quotientGraph_mono`: passing to a subgraph gives a subgraph of the quotient graph.
* `SimpleGraph.IsFlap.image_val`: a flap in the underlying simple graph is a connected set of
  vertices of the multigraph.
* `Graph.exists_isFlap_subset_image_val`: a connected set of vertices avoiding `X` lies in a flap of
  `X`.
* `Graph.exists_finset_components`: the components left in a finite set of vertices by deleting some
  of them.
-/

public section

open Set

namespace Graph

variable {V E : Type*} {G H : Graph V E} {S : Finset (Set V)}

/-- A connected family of a multigraph `G` is a finite set of pairwise disjoint sets of vertices of
`G`, each inducing a connected subgraph. Its members are nonempty, since a connected multigraph has
a vertex. -/
structure IsConnectedFamily (G : Graph V E) (S : Finset (Set V)) : Prop where
  /-- Distinct members are disjoint. -/
  pairwiseDisjoint : (S : Set (Set V)).PairwiseDisjoint id
  /-- Every member consists of vertices of the multigraph. -/
  subset_vertexSet : ∀ A ∈ S, A ⊆ V(G)
  /-- Every member induces a connected subgraph. -/
  connected : ∀ A ∈ S, (G.induce A).Connected

/-- The members of a connected family are nonempty. -/
theorem IsConnectedFamily.nonempty (hS : G.IsConnectedFamily S) {A : Set V} (hA : A ∈ S) :
    A.Nonempty :=
  (hS.connected A hA).nonempty

/-- A connected family of a subgraph is a connected family of the whole multigraph. -/
theorem IsConnectedFamily.mono (hHG : H ≤ G) (hS : H.IsConnectedFamily S) :
    G.IsConnectedFamily S where
  pairwiseDisjoint := hS.pairwiseDisjoint
  subset_vertexSet A hA := (hS.subset_vertexSet A hA).trans hHG.vertexSet_mono
  connected A hA := by
    have h := connected_iff_forall_reachable.mp (hS.connected A hA)
    refine connected_iff_forall_reachable.mpr ⟨h.1, fun x y hx hy ↦ (h.2 hx hy).mono ?_⟩
    exact ⟨subset_rfl, fun e x y hxy ↦ ⟨hHG.isLink_mono hxy.1, hxy.2⟩⟩

/-- The quotient graph of a family `S` of vertex sets of `G`: the simple graph on `S` in which two
distinct members are adjacent when some edge of `G` has one end in each. -/
def quotientGraph (G : Graph V E) (S : Finset (Set V)) : SimpleGraph S :=
  SimpleGraph.fromRel fun A B ↦ ∃ x ∈ (A : Set V), ∃ y ∈ (B : Set V), G.Adj x y

@[simp]
theorem quotientGraph_adj {A B : S} : (G.quotientGraph S).Adj A B ↔
    A ≠ B ∧ ∃ x ∈ (A : Set V), ∃ y ∈ (B : Set V), G.Adj x y := by
  simp only [quotientGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ or_iff_left_of_imp ?_
  rintro ⟨x, hx, y, hy, hxy⟩
  exact ⟨y, hy, x, hx, hxy.symm⟩

/-- The quotient graph of a family in a subgraph is a subgraph of its quotient graph in the whole
multigraph. -/
theorem quotientGraph_mono (hHG : H ≤ G) (S : Finset (Set V)) :
    H.quotientGraph S ≤ G.quotientGraph S := fun A B hAB ↦ by
  obtain ⟨hne, x, hx, y, hy, e, he⟩ := quotientGraph_adj.mp hAB
  exact quotientGraph_adj.mpr ⟨hne, x, hx, y, hy, e, hHG.isLink_mono he⟩

/-! ### The components left by deleting vertices -/

/-- A flap of `X` in the simple graph underlying `G`, regarded as a set of vertices of `G`, avoids
`X` and is connected in `G`. -/
theorem _root_.SimpleGraph.IsFlap.image_val {X : Set V} {C : Set V(G)}
    (hC : G.toSimpleGraph.IsFlap (Subtype.val ⁻¹' X) C) :
    Subtype.val '' C ⊆ V(G) ∧ Disjoint X (Subtype.val '' C) ∧
      (G.induce (Subtype.val '' C)).Connected := by
  have hCV : Subtype.val '' C ⊆ V(G) := Subtype.coe_image_subset _ _
  refine ⟨hCV, disjoint_image_right.mpr hC.disjoint, connected_iff_toSimpleGraph_connected.mpr <|
    (G.toSimpleGraphInduceIso _ hCV).connected_iff.mpr ?_⟩
  change (G.toSimpleGraph.induce (Subtype.val ⁻¹' (Subtype.val '' C))).Connected
  rw [preimage_image_eq _ Subtype.val_injective]
  exact hC.connected

/-- Every connected set of vertices of `G` avoiding `X` lies in a flap of `X` in the simple graph
underlying `G`. -/
theorem exists_isFlap_subset_image_val {X C : Set V} (hC : C ⊆ V(G)) (hXC : Disjoint X C)
    (hconn : (G.induce C).Connected) :
    ∃ D, G.toSimpleGraph.IsFlap (Subtype.val ⁻¹' X) D ∧ C ⊆ Subtype.val '' D := by
  obtain ⟨D, hD, hCD⟩ := SimpleGraph.exists_isFlap_superset
    ((G.toSimpleGraphInduceIso C hC).connected_iff.mp
      (connected_iff_toSimpleGraph_connected.mp hconn)) (hXC.preimage Subtype.val)
  exact ⟨D, hD, fun v hv ↦ ⟨⟨v, hC hv⟩, hCD hv, rfl⟩⟩

/-- **The components left by deleting vertices.** For a finite set `S` of vertices and a set `Y`,
there are finitely many pairwise disjoint connected subsets of `S` avoiding `Y` such that every
connected subset of `S` avoiding `Y` lies in one of them. They are the components left in `S` by
deleting `Y`. -/
theorem exists_finset_components (G : Graph V E) {S : Set V} (hS : S.Finite) (Y : Set V) :
    ∃ 𝒟 : Finset (Finset V), (𝒟 : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ D ∈ 𝒟, (D : Set V) ⊆ S ∧ Disjoint Y D ∧ (G.induce D).Connected) ∧
      ∀ C ⊆ S, Disjoint Y C → (G.induce C).Connected → ∃ D ∈ 𝒟, C ⊆ D := by
  classical
  have : Finite V(G.induce S) := hS.to_subtype
  have hfin (C : Set V(G.induce S)) : (Subtype.val '' C).Finite := toFinite _
  let 𝓕 : Set (Set V(G.induce S)) := {C | (G.induce S).toSimpleGraph.IsFlap (Subtype.val ⁻¹' Y) C}
  refine ⟨(toFinite 𝓕).toFinset.image fun C ↦ (hfin C).toFinset, ?_, ?_, ?_⟩
  · simp only [Finset.coe_image, Finite.coe_toFinset]
    rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
    simp only [Function.onFun, id, Finite.disjoint_toFinset,
      disjoint_image_iff Subtype.val_injective]
    by_contra h
    exact hne (by rw [hC.eq_of_inter_nonempty hD (not_disjoint_iff_nonempty_inter.mp h)])
  · simp only [Finset.forall_mem_image, Finite.mem_toFinset, Finite.coe_toFinset]
    intro C hC
    obtain ⟨hCS, hYC, hconn⟩ := hC.image_val
    replace hCS := hCS.trans_eq (vertexSet_induce ..)
    exact ⟨hCS, hYC, by rwa [induce_induce_of_subset G hCS] at hconn⟩
  · intro C hC hYC hconn
    obtain ⟨D, hD, hCD⟩ := exists_isFlap_subset_image_val (G := G.induce S) hC hYC
      (by rwa [induce_induce_of_subset G hC])
    exact ⟨_, Finset.mem_image_of_mem _ ((toFinite 𝓕).mem_toFinset.mpr hD),
      hCD.trans_eq (hfin D).coe_toFinset.symm⟩

end Graph
