/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Basic

/-!
# Neighbour sets read off edge windows

The pairs containing a vertex `u` are the incidence set of `u` in the complete graph,
`(⊤ : SimpleGraph V).incidenceSet u`. The neighbour set of `u` in a graph `G` is read off the edges
of `G` among these pairs: it is a given set `s` exactly when those edges are the pairs joining
`u` to `s`.

The same applies to two distinct vertices `u` and `v`, whose neighbour sets are read off the
edges among the pairs containing one of them, the pair `s(u, v)` being shared. The prescribed
neighbour sets `s` and `t` have to agree on whether `u` and `v` are adjacent. For a finite
vertex type with `n = |V|`, there are `2 n - 3` such pairs.

## Main results

* `SimpleGraph.image_mkEmbedding_subset_incidenceSet_top`: the pairs joining `u` to a set
  `s ∌ u` contain `u`.
* `SimpleGraph.card_incidenceFinset_top_union`: two distinct vertices of a finite vertex type have
  `2 n - 3` pairs containing one of them.
* `SimpleGraph.neighborSet_eq_iff_edgeSet_inter_incidenceSet_top`: the neighbour set of `u` is `s`
  exactly when the edges among the pairs containing `u` are the pairs joining `u` to `s`.
* `SimpleGraph.neighborSet_eq_and_neighborSet_eq_iff_edgeSet_inter_incidenceSet_top`: the same for
  two distinct vertices.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- The pairs joining `u` to a set `s ∌ u` contain `u`. -/
theorem image_mkEmbedding_subset_incidenceSet_top {u : V} {s : Set V} (hu : u ∉ s) :
    Sym2.mkEmbedding u '' s ⊆ (⊤ : SimpleGraph V).incidenceSet u := by
  rintro e ⟨x, hx, rfl⟩
  rw [Sym2.mkEmbedding_apply, mem_incidenceSet, top_adj]
  exact fun h => hu (h ▸ hx)

/-- Two distinct vertices `u` and `v` have `2 |V| - 3` pairs containing one of them. -/
theorem card_incidenceFinset_top_union [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    #((⊤ : SimpleGraph V).incidenceFinset u ∪ (⊤ : SimpleGraph V).incidenceFinset v) =
      2 * Fintype.card V - 3 := by
  have h := card_union_add_card_inter ((⊤ : SimpleGraph V).incidenceFinset u)
    ((⊤ : SimpleGraph V).incidenceFinset v)
  have hinter : (⊤ : SimpleGraph V).incidenceFinset u ∩ (⊤ : SimpleGraph V).incidenceFinset v =
      {s(u, v)} := by
    rw [← coe_inj, coe_inter, coe_incidenceFinset, coe_incidenceFinset, coe_singleton]
    exact incidenceSet_inter_incidenceSet_of_adj _ ((top_adj u v).2 huv)
  rw [hinter, card_singleton, card_incidenceFinset_eq_degree, card_incidenceFinset_eq_degree,
    complete_graph_degree, complete_graph_degree] at h
  have h2 : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩
  omega

/-- The neighbour set of `u` is `s` exactly when the edges among the pairs containing `u` are the
pairs joining `u` to `s`. -/
theorem neighborSet_eq_iff_edgeSet_inter_incidenceSet_top (G : SimpleGraph V) (u : V)
    (s : Set V) : G.neighborSet u = s ↔
      G.edgeSet ∩ (⊤ : SimpleGraph V).incidenceSet u = Sym2.mkEmbedding u '' s := by
  rw [edgeSet_inter_incidenceSet_of_le le_top, incidenceSet_eq_image_neighborSet]
  exact (Sym2.mkEmbedding u).injective.image_injective.eq_iff.symm

/-- For distinct vertices `u` and `v`, a pair joining `u` to `s` that contains `v` is `s(u, v)`,
so it joins `v` to `t` whenever `v ∈ s` forces `u ∈ t`. -/
private theorem mem_image_mkEmbedding_of_mem_incidenceSet_top {u v : V} (huv : u ≠ v)
    {s t : Set V} (hst : v ∈ s → u ∈ t) {e : Sym2 V} (he : e ∈ Sym2.mkEmbedding u '' s)
    (hev : e ∈ (⊤ : SimpleGraph V).incidenceSet v) : e ∈ Sym2.mkEmbedding v '' t := by
  obtain ⟨x, hx, rfl⟩ := he
  rw [Sym2.mkEmbedding_apply] at hev ⊢
  have hxv : s(u, x) = s(u, v) := by
    rw [← Set.mem_singleton_iff,
      ← incidenceSet_inter_incidenceSet_of_adj _ ((top_adj u v).2 huv)]
    refine ⟨?_, hev⟩
    rw [mk'_mem_incidenceSet_left_iff, ← mem_edgeSet]
    exact incidenceSet_subset _ v hev
  obtain rfl := Sym2.congr_right.1 hxv
  exact ⟨u, hst hx, by rw [Sym2.mkEmbedding_apply, Sym2.eq_swap]⟩

/-- An edge of `G` among the pairs joining `u` to a set contains `u`. -/
private theorem mem_incidenceSet_top_of_mem_image_mkEmbedding {G : SimpleGraph V} {u : V}
    {s : Set V} {e : Sym2 V} (hE : e ∈ G.edgeSet) (he : e ∈ Sym2.mkEmbedding u '' s) :
    e ∈ (⊤ : SimpleGraph V).incidenceSet u := by
  obtain ⟨x, -, rfl⟩ := he
  rw [Sym2.mkEmbedding_apply, mem_incidenceSet, top_adj]
  exact (G.mem_edgeSet.1 hE).ne

/-- For two distinct vertices `u` and `v` and sets `s` and `t` that agree on whether `u` and `v` are
adjacent, the neighbour sets of `u` and `v` are `s` and `t` exactly when the edges among
the pairs containing `u` or `v` are the pairs joining `u` to `s` and `v` to `t`. -/
theorem neighborSet_eq_and_neighborSet_eq_iff_edgeSet_inter_incidenceSet_top
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) {s t : Set V} (hst : v ∈ s ↔ u ∈ t) :
    G.neighborSet u = s ∧ G.neighborSet v = t ↔ G.edgeSet ∩
      ((⊤ : SimpleGraph V).incidenceSet u ∪ (⊤ : SimpleGraph V).incidenceSet v) =
      Sym2.mkEmbedding u '' s ∪ Sym2.mkEmbedding v '' t := by
  rw [neighborSet_eq_iff_edgeSet_inter_incidenceSet_top G u,
    neighborSet_eq_iff_edgeSet_inter_incidenceSet_top G v]
  simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_union]
  constructor
  · rintro ⟨h₁, h₂⟩ e
    constructor
    · rintro ⟨hE, hI | hJ⟩
      · exact .inl ((h₁ e).1 ⟨hE, hI⟩)
      · exact .inr ((h₂ e).1 ⟨hE, hJ⟩)
    · rintro (he | he)
      · exact ⟨((h₁ e).2 he).1, .inl ((h₁ e).2 he).2⟩
      · exact ⟨((h₂ e).2 he).1, .inr ((h₂ e).2 he).2⟩
  · intro h
    refine ⟨fun e => ⟨fun ⟨hE, hI⟩ => ?_, fun he => ?_⟩,
      fun e => ⟨fun ⟨hE, hJ⟩ => ?_, fun he => ?_⟩⟩
    · rcases (h e).1 ⟨hE, .inl hI⟩ with he | he
      · exact he
      · exact mem_image_mkEmbedding_of_mem_incidenceSet_top huv.symm hst.2 he hI
    · have hE := ((h e).2 (.inl he)).1
      exact ⟨hE, mem_incidenceSet_top_of_mem_image_mkEmbedding hE he⟩
    · rcases (h e).1 ⟨hE, .inr hJ⟩ with he | he
      · exact mem_image_mkEmbedding_of_mem_incidenceSet_top huv hst.1 he hJ
      · exact he
    · have hE := ((h e).2 (.inr he)).1
      exact ⟨hE, mem_incidenceSet_top_of_mem_image_mkEmbedding hE he⟩

end SimpleGraph
