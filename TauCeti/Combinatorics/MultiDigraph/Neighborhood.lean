/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Neighbourhoods and edges between vertex sets in a multidigraph

For a multidigraph `G` and finite sets `S`, `T` of vertices, `G.interedges S T` is the finset of
edges with source in `S` and target in `T`, parallel edges listed separately. The edges leaving
`S` are `G.interedges S Sᶜ`. Together with the edges inside `S` they make up all the edges with
source in `S`, and these number `∑ v ∈ S, G.outDegree v`
(`TauCeti.MultiDigraph.card_interedges_add_card_interedges_compl`).

The out-neighbourhood is kept in two forms, since vertex expansion compares the number of distinct
neighbours with the number of edges:

* `G.outNeighborFinset S` is the set of distinct targets of edges leaving vertices of `S`;
* `G.outNeighborMultiset S` lists the target of every edge with source in `S`, so that a vertex `w`
  occurs once for every edge from `S` to `w`
  (`TauCeti.MultiDigraph.count_outNeighborMultiset`).

The multiset has `∑ v ∈ S, G.outDegree v` elements and its underlying finset is the
out-neighbourhood; hence the out-neighbourhood of `S` has at most `∑ v ∈ S, G.outDegree v`
vertices, and at most `r * #S` in a multidigraph regular of degree `r`
(`TauCeti.MultiDigraph.IsRegularOfDegree.card_outNeighborFinset_le`). The neighbourhoods of a
single vertex `v` are those of `{v}`.

For the edges leaving `S`, `G.repeatCount S` is their number minus the number of distinct vertices
they reach (`TauCeti.MultiDigraph.repeatCount_add_card_outNeighborFinset_sdiff`).
-/

public section

open Finset

namespace TauCeti

namespace MultiDigraph

variable {V E : Type*} (G : MultiDigraph V E) [Fintype E] [DecidableEq V]

section Interedges

/-- The edges from `S` to `T`: the edges with source in `S` and target in `T`, parallel edges
listed separately. In particular `G.interedges S Sᶜ` consists of the edges leaving `S`. -/
def interedges (S T : Finset V) : Finset E := {e | G.src e ∈ S ∧ G.tgt e ∈ T}

variable {G} {S S' T T' : Finset V} {e : E}

@[simp]
theorem mem_interedges : e ∈ G.interedges S T ↔ G.src e ∈ S ∧ G.tgt e ∈ T := by
  simp [interedges]

theorem interedges_mono (hS : S ⊆ S') (hT : T ⊆ T') : G.interedges S T ⊆ G.interedges S' T' :=
  fun _ he ↦ by
    rw [mem_interedges] at he ⊢
    exact ⟨hS he.1, hT he.2⟩

/-- The edges from a single vertex `v` to anywhere are the out-edges of `v`. -/
@[simp]
theorem interedges_singleton_univ [Fintype V] (v : V) :
    G.interedges {v} univ = G.outEdges v := by
  ext; simp

/-- The edges from anywhere to a single vertex `v` are the in-edges of `v`. -/
@[simp]
theorem interedges_univ_singleton [Fintype V] (v : V) :
    G.interedges univ {v} = G.inEdges v := by
  ext; simp

variable (G)

/-- The edges with source in `S` number `∑ v ∈ S, G.outDegree v`. -/
theorem card_filter_src_mem (S : Finset V) :
    #{e | G.src e ∈ S} = ∑ v ∈ S, G.outDegree v := by
  rw [← sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← card_outEdges]
  congr 1
  ext
  simp

/-- The edges with target in `T` number `∑ v ∈ T, G.inDegree v`. -/
theorem card_filter_tgt_mem (T : Finset V) :
    #{e | G.tgt e ∈ T} = ∑ v ∈ T, G.inDegree v := by
  rw [← sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← card_inEdges]
  congr 1
  ext
  simp

/-- The edges from `S` to anywhere number `∑ v ∈ S, G.outDegree v`. -/
theorem card_interedges_univ_right [Fintype V] (S : Finset V) :
    #(G.interedges S univ) = ∑ v ∈ S, G.outDegree v := by
  rw [← card_filter_src_mem]
  congr 1
  ext e
  simp

/-- The edges with target in `T` number `∑ v ∈ T, G.inDegree v`. -/
theorem card_interedges_univ_left [Fintype V] (T : Finset V) :
    #(G.interedges univ T) = ∑ v ∈ T, G.inDegree v := by
  rw [← card_filter_tgt_mem]
  congr 1
  ext e
  simp

/-- Every edge with source in `S` either stays in `S` or leaves it, so the edges inside `S` and
the edges leaving `S` together number `∑ v ∈ S, G.outDegree v`. More generally the same holds
for the edges from `S` into `T` and into its complement. -/
theorem card_interedges_add_card_interedges_compl [Fintype V] (S T : Finset V) :
    #(G.interedges S T) + #(G.interedges S Tᶜ) = ∑ v ∈ S, G.outDegree v := by
  rw [← card_interedges_univ_right,
    ← card_filter_add_card_filter_not (s := G.interedges S univ) (fun e ↦ G.tgt e ∈ T)]
  congr 2 <;> ext e <;> simp

end Interedges

section OutNeighbor

/-- The out-neighbourhood of a set `S` of vertices: the distinct targets of the edges whose source
lies in `S`. The out-neighbourhood of a vertex `v` is that of `{v}`. -/
def outNeighborFinset (S : Finset V) : Finset V :=
  (univ.filter fun e ↦ G.src e ∈ S).image G.tgt

/-- The out-neighbourhood of `S` as a multiset: the target of every edge whose source lies in `S`,
so that each vertex occurs once for every edge from `S` to it. -/
def outNeighborMultiset (S : Finset V) : Multiset V :=
  (univ.filter fun e ↦ G.src e ∈ S).val.map G.tgt

variable {G} {S T : Finset V} {w : V}

@[simp]
theorem mem_outNeighborFinset : w ∈ G.outNeighborFinset S ↔ ∃ e, G.src e ∈ S ∧ G.tgt e = w := by
  simp [outNeighborFinset]

@[simp]
theorem toFinset_outNeighborMultiset :
    (G.outNeighborMultiset S).toFinset = G.outNeighborFinset S := by
  ext
  simp [outNeighborMultiset, outNeighborFinset]

@[simp]
theorem mem_outNeighborMultiset : w ∈ G.outNeighborMultiset S ↔ w ∈ G.outNeighborFinset S := by
  rw [← toFinset_outNeighborMultiset, Multiset.mem_toFinset]

variable (G) in
/-- A vertex `w` occurs in the multiset out-neighbourhood of `S` once for every edge from `S`
to `w`. -/
@[simp]
theorem count_outNeighborMultiset (S : Finset V) (w : V) :
    (G.outNeighborMultiset S).count w = #(G.interedges S {w}) := by
  rw [outNeighborMultiset, Multiset.count_map, ← Finset.filter_val, Finset.filter_filter]
  simp only [← card_val]
  congr 2
  ext e
  simp [eq_comm]

variable (G) in
/-- The multiset out-neighbourhood of `S` has one element for every edge with source in `S`. -/
@[simp]
theorem card_outNeighborMultiset (S : Finset V) :
    Multiset.card (G.outNeighborMultiset S) = ∑ v ∈ S, G.outDegree v := by
  rw [outNeighborMultiset, Multiset.card_map, card_val, card_filter_src_mem]

variable (G) in
/-- The out-neighbourhood of `S` has at most as many vertices as there are edges with source in
`S`. -/
theorem card_outNeighborFinset_le (S : Finset V) :
    #(G.outNeighborFinset S) ≤ ∑ v ∈ S, G.outDegree v := by
  rw [← toFinset_outNeighborMultiset, ← card_outNeighborMultiset]
  exact Multiset.toFinset_card_le _

/-- In a multidigraph regular of degree `r`, a set `S` of vertices has at most `r * #S`
out-neighbours. -/
theorem IsRegularOfDegree.card_outNeighborFinset_le {r : ℕ}
    (h : G.IsRegularOfDegree r) (S : Finset V) : #(G.outNeighborFinset S) ≤ r * #S := by
  simpa [h.outDegree_eq, mul_comm] using G.card_outNeighborFinset_le S

variable (G) in
/-- If every arc has a reverse, both endpoints of every internal arc of `S` are
out-neighbours of `S`. Restricting to these neighbours preserves all internal arcs. -/
theorem interedges_inter_outNeighborFinset
    (hrev : ∀ e, ∃ e', G.src e' = G.tgt e ∧ G.tgt e' = G.src e) (S : Finset V) :
    G.interedges (G.outNeighborFinset S ∩ S) (G.outNeighborFinset S ∩ S) = G.interedges S S := by
  apply Subset.antisymm (interedges_mono inter_subset_right inter_subset_right)
  intro e he
  rw [mem_interedges] at he ⊢
  obtain ⟨e', hs, ht⟩ := hrev e
  exact ⟨mem_inter.mpr ⟨mem_outNeighborFinset.mpr ⟨e', hs.symm ▸ he.2, ht⟩, he.1⟩,
    mem_inter.mpr ⟨mem_outNeighborFinset.mpr ⟨e, he.1, rfl⟩, he.2⟩⟩

variable (G) in
/-- The targets of the edges from `S` to `T` are the out-neighbours of `S` in `T`. -/
@[simp]
theorem image_tgt_interedges (S T : Finset V) :
    (G.interedges S T).image G.tgt = G.outNeighborFinset S ∩ T := by
  rw [← filter_mem_eq_inter, outNeighborFinset, filter_image, filter_filter, interedges]

variable (G) in
/-- The out-neighbours of `S` in `T` are at most as many as the edges from `S` to `T`. -/
theorem card_outNeighborFinset_inter_le_card_interedges (S T : Finset V) :
    #(G.outNeighborFinset S ∩ T) ≤ #(G.interedges S T) := by
  rw [← image_tgt_interedges]
  exact card_image_le

theorem outNeighborFinset_mono (h : S ⊆ T) : G.outNeighborFinset S ⊆ G.outNeighborFinset T :=
  fun _ hw ↦ by
    obtain ⟨e, he, rfl⟩ := mem_outNeighborFinset.1 hw
    exact mem_outNeighborFinset.2 ⟨e, h he, rfl⟩

@[simp]
theorem outNeighborFinset_empty : G.outNeighborFinset ∅ = ∅ := by
  ext; simp

theorem outNeighborFinset_union :
    G.outNeighborFinset (S ∪ T) = G.outNeighborFinset S ∪ G.outNeighborFinset T := by
  classical
  simp only [outNeighborFinset, mem_union, filter_or, image_union]

/-- The out-neighbourhood of a set is the union of the out-neighbourhoods of its vertices. -/
theorem outNeighborFinset_eq_biUnion (S : Finset V) :
    G.outNeighborFinset S = S.biUnion fun v ↦ G.outNeighborFinset {v} := by
  ext w
  simp only [mem_outNeighborFinset, mem_biUnion, mem_singleton]
  exact ⟨fun ⟨e, he, hw⟩ ↦ ⟨_, he, e, rfl, hw⟩, fun ⟨_, hv, e, he, hw⟩ ↦ ⟨e, he ▸ hv, hw⟩⟩

/-- The multiset out-neighbourhood of a disjoint union is the sum of the multiset
out-neighbourhoods. -/
theorem outNeighborMultiset_union (h : Disjoint S T) :
    G.outNeighborMultiset (S ∪ T) = G.outNeighborMultiset S + G.outNeighborMultiset T := by
  have hd : Disjoint (univ.filter fun e ↦ G.src e ∈ S) (univ.filter fun e ↦ G.src e ∈ T) :=
    disjoint_filter.2 fun _ _ hS hT ↦ disjoint_left.1 h hS hT
  have hST : (univ.filter fun e ↦ G.src e ∈ S ∪ T) =
      (univ.filter fun e ↦ G.src e ∈ S).disjUnion (univ.filter fun e ↦ G.src e ∈ T) hd := by
    ext e
    simp
  rw [outNeighborMultiset, hST, disjUnion_val, Multiset.map_add]
  rfl

end OutNeighbor

section RepeatCount

variable [Fintype V]

/-- The number of repeats among the edges leaving `S`: the number of these edges minus the number
of distinct vertices outside `S` that they reach. -/
def repeatCount (S : Finset V) : ℕ :=
  #(G.interedges S Sᶜ) - #(G.outNeighborFinset S \ S)

/-- The repeats and the out-neighbours of `S` outside `S` together number the edges leaving `S`.
This characterizes `G.repeatCount S`. -/
theorem repeatCount_add_card_outNeighborFinset_sdiff (S : Finset V) :
    G.repeatCount S + #(G.outNeighborFinset S \ S) = #(G.interedges S Sᶜ) := by
  refine Nat.sub_add_cancel ?_
  rw [sdiff_eq_inter_compl]
  exact G.card_outNeighborFinset_inter_le_card_interedges S Sᶜ

@[simp]
theorem repeatCount_empty : G.repeatCount ∅ = 0 := by
  simp [repeatCount, interedges]

/-- No edge leaves the set of all vertices, so it has no repeats. -/
@[simp]
theorem repeatCount_univ : G.repeatCount univ = 0 := by
  simp [repeatCount, interedges]

/-- There are no repeats exactly when the boundary edges have distinct targets. -/
theorem repeatCount_eq_zero_iff (S : Finset V) :
    G.repeatCount S = 0 ↔ Set.InjOn G.tgt (G.interedges S Sᶜ) := by
  rw [← card_image_iff, image_tgt_interedges, ← sdiff_eq_inter_compl,
    ← repeatCount_add_card_outNeighborFinset_sdiff]
  omega

/-- The excess of the outgoing edge count over the number of distinct neighbours
comes from repeated outside targets and the excess of internal edges over internal targets.
The additive form avoids truncated subtraction. -/
theorem card_outNeighborFinset_add_card_interedges_add_repeatCount (S : Finset V) :
    #(G.outNeighborFinset S) + #(G.interedges S S) + G.repeatCount S =
      (∑ v ∈ S, G.outDegree v) + #(G.outNeighborFinset S ∩ S) := by
  have := G.repeatCount_add_card_outNeighborFinset_sdiff S
  have := G.card_interedges_add_card_interedges_compl S S
  have := card_sdiff_add_card_inter (G.outNeighborFinset S) S
  omega

end RepeatCount

end MultiDigraph

end TauCeti
