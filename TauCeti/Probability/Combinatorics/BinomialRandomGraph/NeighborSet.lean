/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.NeighborSetWindow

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
with Mathlib's `SimpleGraph.incidenceFinset`; the deterministic reading of neighbour sets off
these edge windows is in `TauCeti.Combinatorics.SimpleGraph.NeighborSetWindow`.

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

variable [Fintype V] [DecidableEq V]

/-- The pairs containing `u` are non-diagonal. -/
private theorem coe_incidenceFinset_top_subset (u : V) :
    ((⊤ : SimpleGraph V).incidenceFinset u : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  rw [coe_incidenceFinset]
  exact (incidenceSet_subset _ u).trans (edgeSet_subset_compl_diagSet _)

/-- The pairs joining `u` to a finite set `s ∌ u` contain `u`. -/
private theorem map_mkEmbedding_subset_incidenceFinset_top {u : V} {s : Finset V} (hu : u ∉ s) :
    s.map (Sym2.mkEmbedding u) ⊆ (⊤ : SimpleGraph V).incidenceFinset u := by
  rw [← coe_subset, coe_map, coe_incidenceFinset]
  exact image_mkEmbedding_subset_incidenceSet_top hu

omit [DecidableEq V] in
/-- **Neighbourhood laws.** In `G(V, p)` the neighbour set of a vertex `u` is a given finite set
`s` not containing `u` with probability `p ^ #s * (1 - p) ^ (|V| - 1 - #s)`. -/
theorem binomialRandom_real_setOf_neighborSet_eq (p : I) {u : V} {s : Finset V} (hu : u ∉ s) :
    G(V, p).real {G | G.neighborSet u = s} =
      (p : ℝ) ^ #s * (1 - p : ℝ) ^ (Fintype.card V - 1 - #s) := by
  classical
  have hI : (⊤ : SimpleGraph V).incidenceSet u = ↑((⊤ : SimpleGraph V).incidenceFinset u) :=
    (coe_incidenceFinset _ u).symm
  have hA : Sym2.mkEmbedding u '' ↑s = ↑(s.map (Sym2.mkEmbedding u)) := (coe_map _ s).symm
  simp_rw [neighborSet_eq_iff_edgeSet_inter_incidenceSet_top _ u, hI, hA]
  rw [binomialRandom_real_setOf_edgeSet_inter_eq p (coe_incidenceFinset_top_subset u)
    (map_mkEmbedding_subset_incidenceFinset_top hu), card_map, card_incidenceFinset_eq_degree,
    complete_graph_degree]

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
  have hI : (⊤ : SimpleGraph V).incidenceSet u ∪ (⊤ : SimpleGraph V).incidenceSet v =
      ↑((⊤ : SimpleGraph V).incidenceFinset u ∪ (⊤ : SimpleGraph V).incidenceFinset v) := by
    rw [coe_union, coe_incidenceFinset, coe_incidenceFinset]
  have hA : Sym2.mkEmbedding u '' ↑s ∪ Sym2.mkEmbedding v '' ↑t =
      ↑(s.map (Sym2.mkEmbedding u) ∪ t.map (Sym2.mkEmbedding v)) := by
    rw [coe_union, coe_map, coe_map]
  simp_rw [neighborSet_eq_and_neighborSet_eq_iff_edgeSet_inter_incidenceSet_top _ huv
    (mem_coe.not.2 hu) (mem_coe.not.2 hv) (by simpa only [mem_coe] using hst), hI, hA]
  rw [binomialRandom_real_setOf_edgeSet_inter_eq p hS
    (union_subset_union (map_mkEmbedding_subset_incidenceFinset_top hu)
      (map_mkEmbedding_subset_incidenceFinset_top hv)),
    card_incidenceFinset_top_union huv]

end SimpleGraph
