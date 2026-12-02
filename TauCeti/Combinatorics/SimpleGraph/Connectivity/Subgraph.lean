/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Neighbours along a path and paths that cannot be extended

This file supplements `Mathlib/Combinatorics/SimpleGraph/Connectivity/Subgraph.lean` with facts
about the neighbours of a vertex in the subgraph `p.toSubgraph` spanned by a path `p`, and with the
existence of paths that cannot be extended inside a subgraph of a finite graph.

## Main results

* `SimpleGraph.Walk.IsPath.exists_ne_toSubgraph_adj`: a vertex of a path other than its ends has
  two distinct neighbours along the path, and
  `SimpleGraph.Walk.IsPath.exists_toSubgraph_adj_ne`: it has one other than any given vertex.
* `SimpleGraph.Walk.IsPath.penultimate_of_toSubgraph_adj`: the only neighbour of the final vertex
  along a path is its penultimate vertex.
* `SimpleGraph.Subgraph.exists_isPath_forall_adj_mem_support`: in a finite graph, every vertex is
  the end of a path in a given subgraph whose start has all of its neighbours in the subgraph on
  the path.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace Walk

variable {u v x : V} {p : G.Walk u v}

/-- A vertex of a path other than its two ends has two distinct neighbours along the path. -/
theorem IsPath.exists_ne_toSubgraph_adj (hp : p.IsPath) (hx : x ∈ p.support) (hxu : x ≠ u)
    (hxv : x ≠ v) : ∃ a b, a ≠ b ∧ p.toSubgraph.Adj x a ∧ p.toSubgraph.Adj x b := by
  obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.mp hx
  have hi0 : i ≠ 0 := by rintro rfl; simp at hxu
  have hil : i < p.length := lt_of_le_of_ne hi (by rintro rfl; simp at hxv)
  obtain ⟨a, b, hab, hn⟩ :=
    Set.ncard_eq_two.mp (hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil)
  refine ⟨a, b, hab, ?_, ?_⟩
  · simpa using hn.symm.subset (mem_insert a {b})
  · simpa using hn.symm.subset (mem_insert_of_mem a rfl)

/-- A vertex of a path other than its two ends has a neighbour along the path other than any given
vertex `w`. -/
theorem IsPath.exists_toSubgraph_adj_ne (hp : p.IsPath) (hx : x ∈ p.support) (hxu : x ≠ u)
    (hxv : x ≠ v) (w : V) : ∃ w', p.toSubgraph.Adj x w' ∧ w' ≠ w := by
  obtain ⟨a, b, hab, ha, hb⟩ := hp.exists_ne_toSubgraph_adj hx hxu hxv
  by_cases haw : a = w
  · exact ⟨b, hb, fun h ↦ hab (haw.trans h.symm)⟩
  · exact ⟨a, ha, haw⟩

/-- The only neighbour of the final vertex of a path along the path is its penultimate vertex; this
is the counterpart of Mathlib's `SimpleGraph.Walk.IsPath.snd_of_toSubgraph_adj` at the other end. -/
theorem IsPath.penultimate_of_toSubgraph_adj {w : V} (hp : p.IsPath)
    (hadj : p.toSubgraph.Adj v w) : p.penultimate = w := by
  have := hp.reverse.snd_of_toSubgraph_adj (by simpa using hadj)
  simpa [snd_reverse] using this

end Walk

namespace Subgraph

/-- In a finite graph, every vertex `x` is the end of a path with edges in a subgraph `K` that
cannot be extended at its start: every `K`-neighbour of its start lies on the path. -/
theorem exists_isPath_forall_adj_mem_support [Finite V] (K : G.Subgraph) (x : V) :
    ∃ (z : V) (q : G.Walk z x), q.IsPath ∧ (∀ e ∈ q.edges, e ∈ K.edgeSet) ∧
      ∀ w, K.Adj z w → w ∈ q.support := by
  suffices h : ∀ n (z : V) (q : G.Walk z x), q.IsPath → (∀ e ∈ q.edges, e ∈ K.edgeSet) →
      Nat.card V - q.length = n → ∃ (z : V) (q : G.Walk z x), q.IsPath ∧
        (∀ e ∈ q.edges, e ∈ K.edgeSet) ∧ ∀ w, K.Adj z w → w ∈ q.support from
    h _ x .nil .nil (by simp) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z q hq hqK hn
  by_cases hext : ∃ w, K.Adj z w ∧ w ∉ q.support
  · obtain ⟨w, hzw, hw⟩ := hext
    have := hq.length_lt_natCard
    refine ih _ ?_ w (.cons (K.adj_sub hzw.symm) q) (hq.cons hw) ?_ rfl
    · simp only [Walk.length_cons]
      omega
    · simp only [Walk.edges_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨K.mem_edgeSet.mpr hzw.symm, hqK⟩
  · push Not at hext
    exact ⟨z, q, hq, hqK, hext⟩

end Subgraph

end SimpleGraph
