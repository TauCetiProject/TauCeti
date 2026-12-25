/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic

/-!
# Neighbourhood laws of `G(V, p)`

Let `n = |V|` for a finite vertex type `V`. The neighbour set of a vertex `u` of a graph is read
off the edges at `u`: it is a given set `s ∌ u` exactly when the edges among the `n - 1` pairs
containing `u` are the pairs joining `u` to `s`. The law of finite edge windows
(`SimpleGraph.binomialRandom_real_setOf_edgeSet_inter_eq`) then gives the law of the neighbour set
of `u` in the binomial random graph `G(V, p)`.

The same applies to two distinct vertices `u` and `v`, whose neighbour sets are read off the
edges among the `2 n - 3` pairs containing one of them, the pair `s(u, v)` being shared. The
prescribed neighbour sets `s ∌ u` and `t ∌ v` have to agree on whether `u` and `v` are adjacent.

The pairs containing `u` are the incidence set of `u` in the complete graph, so they are handled
with Mathlib's `SimpleGraph.incidenceFinset`.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_neighborSet_eq`: the neighbour set of `u` is a given set
  `s ∌ u` with probability `p ^ #s * (1 - p) ^ (n - 1 - #s)`;
* `SimpleGraph.binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq`: the joint law of the
  neighbour sets of two distinct vertices.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset

namespace SimpleGraph

variable {V : Type*}

/-- The edges at `u` are the pairs joining `u` to its neighbours. -/
private theorem incidenceSet_eq_image_neighborSet (G : SimpleGraph V) (u : V) :
    G.incidenceSet u = Sym2.mkEmbedding u '' G.neighborSet u := by
  ext e
  constructor
  · rintro ⟨he, hue⟩
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hue
    exact ⟨x, (mem_neighborSet G u x).2 ((mem_edgeSet G).1 he), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (G.mem_incidenceSet u x).2 hx

/-- The edges of `G` among the pairs containing `u` are the edges of `G` at `u`. -/
private theorem edgeSet_inter_incidenceSet_top (G : SimpleGraph V) (u : V) :
    G.edgeSet ∩ (⊤ : SimpleGraph V).incidenceSet u = G.incidenceSet u :=
  Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, edgeSet_mono le_top h.1, h.2⟩⟩

variable [Fintype V] [DecidableEq V]

/-- The pairs containing `u` are non-diagonal. -/
private theorem coe_incidenceFinset_top_subset (u : V) :
    ((⊤ : SimpleGraph V).incidenceFinset u : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  rw [coe_incidenceFinset]
  exact (incidenceSet_subset _ u).trans (edgeSet_subset_compl_diagSet _)

/-- There are `|V| - 1` pairs containing `u`. -/
private theorem card_incidenceFinset_top (u : V) :
    #((⊤ : SimpleGraph V).incidenceFinset u) = Fintype.card V - 1 := by
  rw [card_incidenceFinset_eq_degree, ← complete_graph_degree u]

/-- The pairs joining `u` to a set `s ∌ u` contain `u`. -/
private theorem map_mkEmbedding_subset_incidenceFinset_top {u : V} {s : Finset V} (hu : u ∉ s) :
    s.map (Sym2.mkEmbedding u) ⊆ (⊤ : SimpleGraph V).incidenceFinset u := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_map.1 he
  rw [mem_incidenceFinset, Sym2.mkEmbedding_apply, mem_incidenceSet, top_adj]
  exact fun h => hu (h ▸ hx)

/-- The only pair containing both of two distinct vertices `u` and `v` is `s(u, v)`. -/
private theorem incidenceFinset_top_inter {u v : V} (huv : u ≠ v) :
    (⊤ : SimpleGraph V).incidenceFinset u ∩ (⊤ : SimpleGraph V).incidenceFinset v = {s(u, v)} := by
  rw [← coe_inj, coe_inter, coe_incidenceFinset, coe_incidenceFinset, coe_singleton]
  exact incidenceSet_inter_incidenceSet_of_adj _ ((top_adj u v).2 huv)

/-- The neighbour set of `u` is `s` exactly when the edges among the pairs containing `u` are the
pairs joining `u` to `s`. -/
private theorem neighborSet_eq_iff (G : SimpleGraph V) (u : V)
    (s : Finset V) : G.neighborSet u = s ↔ G.edgeSet ∩ ↑((⊤ : SimpleGraph V).incidenceFinset u) =
      ↑(s.map (Sym2.mkEmbedding u)) := by
  rw [coe_incidenceFinset, edgeSet_inter_incidenceSet_top, incidenceSet_eq_image_neighborSet,
    coe_map]
  exact (Sym2.mkEmbedding u).injective.image_injective.eq_iff.symm

omit [DecidableEq V] in
/-- **Neighbourhood laws.** In `G(V, p)` the neighbour set of a vertex `u` is a given finite set
`s` not containing `u` with probability `p ^ #s * (1 - p) ^ (|V| - 1 - #s)`. -/
theorem binomialRandom_real_setOf_neighborSet_eq (p : I) {u : V} {s : Finset V} (hu : u ∉ s) :
    G(V, p).real {G | G.neighborSet u = s} =
      (p : ℝ) ^ #s * (1 - p : ℝ) ^ (Fintype.card V - 1 - #s) := by
  classical
  simp_rw [neighborSet_eq_iff _ u s]
  rw [binomialRandom_real_setOf_edgeSet_inter_eq p (coe_incidenceFinset_top_subset u)
    (map_mkEmbedding_subset_incidenceFinset_top hu), card_map, card_incidenceFinset_top]

/-- Two distinct vertices `u` and `v` have `2 |V| - 3` pairs containing one of them. -/
private theorem card_incidenceFinset_top_union {u v : V} (huv : u ≠ v) :
    #((⊤ : SimpleGraph V).incidenceFinset u ∪ (⊤ : SimpleGraph V).incidenceFinset v) =
      2 * Fintype.card V - 3 := by
  have h := card_union_add_card_inter ((⊤ : SimpleGraph V).incidenceFinset u)
    ((⊤ : SimpleGraph V).incidenceFinset v)
  rw [incidenceFinset_top_inter huv, card_singleton, card_incidenceFinset_top,
    card_incidenceFinset_top] at h
  have h2 : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩
  omega

/-- For distinct vertices `u` and `v`, a pair joining `u` to `s` that contains `v` is `s(u, v)`,
so it joins `v` to `t` whenever `v ∈ s` forces `u ∈ t`. -/
private theorem mem_map_mkEmbedding_of_mem_incidenceFinset_top {u v : V} (huv : u ≠ v)
    {s t : Finset V} (hst : v ∈ s → u ∈ t) {e : Sym2 V} (he : e ∈ s.map (Sym2.mkEmbedding u))
    (hev : e ∈ (⊤ : SimpleGraph V).incidenceFinset v) : e ∈ t.map (Sym2.mkEmbedding v) := by
  obtain ⟨x, hx, rfl⟩ := mem_map.1 he
  rw [Sym2.mkEmbedding_apply] at hev ⊢
  have hxv : s(u, x) = s(u, v) := by
    rw [← mem_singleton, ← incidenceFinset_top_inter huv, mem_inter]
    refine ⟨?_, hev⟩
    rw [mem_incidenceFinset, mk'_mem_incidenceSet_left_iff, ← mem_edgeSet]
    exact incidenceSet_subset _ v (mem_incidenceFinset.1 hev)
  obtain rfl := Sym2.congr_right.1 hxv
  exact mem_map.2 ⟨u, hst hx, by rw [Sym2.mkEmbedding_apply, Sym2.eq_swap]⟩

/-- For two distinct vertices `u` and `v` and sets `s ∌ u` and `t ∌ v` that agree on whether `u`
and `v` are adjacent, the neighbour sets of `u` and `v` are `s` and `t` exactly when the edges among
the pairs containing `u` or `v` are the pairs joining `u` to `s` and `v` to `t`. -/
private theorem neighborSet_eq_and_neighborSet_eq_iff (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    {s t : Finset V} (hu : u ∉ s) (hv : v ∉ t) (hst : v ∈ s ↔ u ∈ t) :
    G.neighborSet u = s ∧ G.neighborSet v = t ↔ G.edgeSet ∩
      ↑((⊤ : SimpleGraph V).incidenceFinset u ∪ (⊤ : SimpleGraph V).incidenceFinset v) =
      ↑(s.map (Sym2.mkEmbedding u) ∪ t.map (Sym2.mkEmbedding v)) := by
  have hA := map_mkEmbedding_subset_incidenceFinset_top hu
  have hB := map_mkEmbedding_subset_incidenceFinset_top hv
  rw [neighborSet_eq_iff G u, neighborSet_eq_iff G v, coe_union, coe_union]
  simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_union, mem_coe]
  constructor
  · rintro ⟨h₁, h₂⟩ e
    constructor
    · rintro ⟨hE, hI | hJ⟩
      · exact .inl ((h₁ e).1 ⟨hE, hI⟩)
      · exact .inr ((h₂ e).1 ⟨hE, hJ⟩)
    · rintro (he | he)
      · exact ⟨((h₁ e).2 he).1, .inl (hA he)⟩
      · exact ⟨((h₂ e).2 he).1, .inr (hB he)⟩
  · intro h
    refine ⟨fun e => ⟨fun ⟨hE, hI⟩ => ?_, fun he => ⟨((h e).2 (.inl he)).1, hA he⟩⟩,
      fun e => ⟨fun ⟨hE, hJ⟩ => ?_, fun he => ⟨((h e).2 (.inr he)).1, hB he⟩⟩⟩
    · rcases (h e).1 ⟨hE, .inl hI⟩ with he | he
      · exact he
      · exact mem_map_mkEmbedding_of_mem_incidenceFinset_top huv.symm hst.2 he hI
    · rcases (h e).1 ⟨hE, .inr hJ⟩ with he | he
      · exact mem_map_mkEmbedding_of_mem_incidenceFinset_top huv hst.1 he hJ
      · exact he

/-- **Joint neighbourhood laws.** In `G(V, p)` the neighbour sets of two distinct vertices `u` and
`v` are given finite sets `s ∌ u` and `t ∌ v`, which agree on whether `u` and `v` are adjacent,
with probability `p ^ k * (1 - p) ^ (2 |V| - 3 - k)`, where `k` is the number of pairs joining `u`
to `s` or `v` to `t`. -/
theorem binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq (p : I) {u v : V}
    (huv : u ≠ v) {s t : Finset V} (hu : u ∉ s) (hv : v ∉ t) (hst : v ∈ s ↔ u ∈ t) :
    G(V, p).real {G | G.neighborSet u = s ∧ G.neighborSet v = t} =
      (p : ℝ) ^ #(s.map (Sym2.mkEmbedding u) ∪ t.map (Sym2.mkEmbedding v)) *
        (1 - p : ℝ) ^ (2 * Fintype.card V - 3 -
          #(s.map (Sym2.mkEmbedding u) ∪ t.map (Sym2.mkEmbedding v))) := by
  have hS : (((⊤ : SimpleGraph V).incidenceFinset u ∪ (⊤ : SimpleGraph V).incidenceFinset v :
      Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    rw [coe_union]
    exact Set.union_subset (coe_incidenceFinset_top_subset u) (coe_incidenceFinset_top_subset v)
  simp_rw [neighborSet_eq_and_neighborSet_eq_iff _ huv hu hv hst]
  rw [binomialRandom_real_setOf_edgeSet_inter_eq p hS
    (union_subset_union (map_mkEmbedding_subset_incidenceFinset_top hu)
      (map_mkEmbedding_subset_incidenceFinset_top hv)),
    card_incidenceFinset_top_union huv]

end SimpleGraph
