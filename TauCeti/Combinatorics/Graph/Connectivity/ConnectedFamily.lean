/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.SimpleGraph.Minor.Basic

/-!
# Connected families of vertex sets and their quotient graphs

A finite family of pairwise disjoint connected vertex sets of a multigraph has a quotient graph,
the simple graph in which two members are adjacent when an edge joins them. It is the simple graph
obtained by contracting the members and discarding the other vertices. Loops and the multiplicity
of parallel edges play no role.

## Main definitions

* `Graph.IsConnectedFamily`: a finite set of pairwise disjoint connected vertex sets.
* `Graph.quotientGraph`: the simple graph on the members of a family.

## Main results

* `Graph.IsConnectedFamily.mono`: a connected family of a subgraph is a connected family of the
  whole multigraph.
* `Graph.quotientGraph_mono`: passing to a subgraph gives a subgraph of the quotient graph.
* `Graph.isMinor_toSimpleGraph_iff_exists_isConnectedFamily`: the finite minors of the underlying
  simple graph are the spanning subgraphs of the quotient graphs of connected families.
* `Graph.isMinor_toSimpleGraph_top_iff_exists_isConnectedFamily`: there is a `K_t` minor exactly
  when some connected family with `t` members has a complete quotient graph.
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

/-! ### Quotient graphs and minors -/

/-- A set of vertices of `G` is connected in `G` exactly when it is connected in the underlying
simple graph. -/
theorem connected_induce_iff_toSimpleGraph {A : Set V} (hA : A ⊆ V(G)) :
    (G.induce A).Connected ↔ (G.toSimpleGraph.induce (Subtype.val ⁻¹' A)).Connected :=
  connected_iff_toSimpleGraph_connected.trans (G.toSimpleGraphInduceIso A hA).connected_iff

/-- The quotient graph of a connected family is a minor of the underlying simple graph. Its branch
sets are the members of the family. -/
theorem IsConnectedFamily.isMinor_quotientGraph (hS : G.IsConnectedFamily S) :
    G.toSimpleGraph.IsMinor (G.quotientGraph S) := by
  refine SimpleGraph.MinorModel.isMinor
    ⟨fun A ↦ Subtype.val ⁻¹' (A : Set V), fun A B hAB ↦ ?_, fun A ↦ ?_, fun A B hAB ↦ ?_⟩
  · exact (hS.pairwiseDisjoint A.property B.property (Subtype.coe_injective.ne hAB)).preimage _
  · exact (connected_induce_iff_toSimpleGraph (hS.subset_vertexSet A A.property)).mp
      (hS.connected A A.property)
  · obtain ⟨hne, x, hx, y, hy, hxy⟩ := quotientGraph_adj.mp hAB
    refine ⟨⟨x, hxy.left_mem⟩, hx, ⟨y, hxy.right_mem⟩, hy, fun h ↦ ?_, hxy⟩
    obtain rfl : x = y := congrArg Subtype.val h
    exact (hS.pairwiseDisjoint A.property B.property (Subtype.coe_injective.ne hne)).ne_of_mem
      hx hy rfl

/-- **Minors and connected families.** A graph `H` on finitely many vertices is a minor of the
underlying simple graph of `G` exactly when it is, up to relabelling its vertices, a spanning
subgraph of the quotient graph of a connected family. -/
theorem isMinor_toSimpleGraph_iff_exists_isConnectedFamily {W : Type*} [Finite W]
    {H : SimpleGraph W} : G.toSimpleGraph.IsMinor H ↔ ∃ S : Finset (Set V),
      G.IsConnectedFamily S ∧ ∃ f : H →g G.quotientGraph S, Function.Bijective f := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨S, hS, f, hf⟩ ↦ hS.isMinor_quotientGraph.trans (.of_injective f hf.1)⟩
  obtain ⟨M⟩ := SimpleGraph.isMinor_iff_nonempty.mp h
  have := Fintype.ofFinite W
  let b (w : W) : Set V := Subtype.val '' M.branch w
  have hb {w w'} (h : w ≠ w') : Disjoint (b w) (b w') :=
    (disjoint_image_iff Subtype.val_injective).mpr (M.pairwise_disjoint h)
  have hinj : Function.Injective b := fun w w' h ↦ by
    by_contra hne
    have := hb hne
    rw [← h, disjoint_self] at this
    exact ((M.nonempty_branch w).image _).ne_empty this
  have hmem (w) : b w ∈ Finset.univ.image b := Finset.mem_image_of_mem b (Finset.mem_univ w)
  have hall {p : Set V → Prop} (h : ∀ w, p (b w)) : ∀ A ∈ Finset.univ.image b, p A := by
    simpa using h
  refine ⟨Finset.univ.image b, ⟨?_, hall fun w ↦ Subtype.coe_image_subset _ _, hall fun w ↦ ?_⟩,
    ⟨fun w ↦ ⟨b w, hmem w⟩, fun {w w'} h ↦ ?_⟩, ?_, ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, image_univ]
    rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ h
    exact hb (ne_of_apply_ne b h)
  · rw [connected_induce_iff_toSimpleGraph (Subtype.coe_image_subset _ _),
      preimage_image_eq _ Subtype.val_injective]
    exact M.connected w
  · obtain ⟨x, hx, y, hy, hxy⟩ := M.exists_adj w w' h
    exact quotientGraph_adj.mpr ⟨fun e ↦ h.ne (hinj (congrArg Subtype.val e)),
      x, mem_image_of_mem _ hx, y, mem_image_of_mem _ hy, hxy.2⟩
  · exact fun w w' h ↦ hinj (congrArg Subtype.val h)
  · rintro ⟨A, hA⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨w, rfl⟩

/-- **Complete minors and connected families.** The underlying simple graph of `G` has a `K_t`
minor exactly when some connected family with `t` members has a complete quotient graph. -/
theorem isMinor_toSimpleGraph_top_iff_exists_isConnectedFamily {t : ℕ} :
    G.toSimpleGraph.IsMinor (⊤ : SimpleGraph (Fin t)) ↔
      ∃ S : Finset (Set V), G.IsConnectedFamily S ∧ S.card = t ∧ G.quotientGraph S = ⊤ := by
  constructor
  · intro h
    obtain ⟨S, hS, f, hf⟩ := isMinor_toSimpleGraph_iff_exists_isConnectedFamily.mp h
    refine ⟨S, hS, by simpa using (Nat.card_eq_of_bijective f hf).symm, ?_⟩
    refine eq_top_iff.mpr fun A B hAB ↦ ?_
    obtain ⟨i, rfl⟩ := hf.2 A
    obtain ⟨j, rfl⟩ := hf.2 B
    exact f.map_adj (ne_of_apply_ne f hAB)
  · rintro ⟨S, hS, hcard, htop⟩
    have h := hS.isMinor_quotientGraph
    rw [htop] at h
    exact h.of_top (S.equivFinOfCardEq hcard).symm.toEmbedding

end Graph
