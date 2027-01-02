/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flap

/-!
# Flaps of multigraphs

A flap of a set `X` of vertices is a component of what is left after deleting `X`. Loops and
parallel edges play no role, so the flaps of a multigraph are those of its underlying simple graph,
where they are sets of elements of the vertex subtype. This file passes between them and the
connected sets of vertices of the multigraph, and decomposes what is left in a finite set of
vertices by deleting some of them.

## Main results

* `SimpleGraph.IsFlap.connected_induce_image_val`: a flap in the underlying simple graph is a
  connected set of vertices of the multigraph.
* `Graph.exists_isFlap_subset_image_val`: a connected set of vertices avoiding `X` lies in a flap of
  `X`.
* `Graph.exists_finset_components`: the components left in a finite set of vertices by deleting some
  of them. They are the flaps of the deleted set in the simple graph underlying the subgraph induced
  on the finite set, regarded as sets of vertices of the multigraph.
-/

public section

open Set

namespace Graph

variable {V E : Type*} {G : Graph V E}

/-- A flap of `X` in the simple graph underlying `G`, regarded as a set of vertices of `G`, avoids
`X` and is connected in `G`. -/
theorem _root_.SimpleGraph.IsFlap.connected_induce_image_val {X : Set V} {C : Set V(G)}
    (hC : G.toSimpleGraph.IsFlap (Subtype.val ⁻¹' X) C) :
    Subtype.val '' C ⊆ V(G) ∧ Disjoint X (Subtype.val '' C) ∧
      (G.induce (Subtype.val '' C)).Connected := by
  have hCV : Subtype.val '' C ⊆ V(G) := Subtype.coe_image_subset _ _
  refine ⟨hCV, disjoint_image_right.mpr hC.disjoint, connected_iff_toSimpleGraph_connected.mpr <|
    (G.toSimpleGraphInduceIso _ hCV).connected_iff.mpr ?_⟩
  have hset : {v : V(G) | (v : V) ∈ Subtype.val '' C} = C := by ext; simp
  rw [hset]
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
    obtain ⟨hCS, hYC, hconn⟩ := hC.connected_induce_image_val
    replace hCS := hCS.trans_eq (vertexSet_induce ..)
    exact ⟨hCS, hYC, by rwa [induce_induce_of_subset G hCS] at hconn⟩
  · intro C hC hYC hconn
    obtain ⟨D, hD, hCD⟩ := exists_isFlap_subset_image_val (G := G.induce S) hC hYC
      (by rwa [induce_induce_of_subset G hC])
    exact ⟨_, Finset.mem_image_of_mem _ ((toFinite 𝓕).mem_toFinset.mpr hD),
      hCD.trans_eq (hfin D).coe_toFinset.symm⟩

end Graph
