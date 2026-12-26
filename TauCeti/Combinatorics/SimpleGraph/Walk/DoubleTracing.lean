/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.Network.Eulerian.Criterion
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Closed walks crossing every edge once in each direction

In a finite connected graph there is, from every vertex, a closed walk that crosses every edge
exactly once in each direction, a *bidirectional double tracing* of the graph. In terms of darts,
the oriented edges of the graph, the list of darts of the walk has no repetition and contains every
dart. Such a walk visits every vertex. Around a tree with `n` vertices it is the closed walk of a
depth-first search, of length `2 (n - 1)`; it turns a sum over the edges of a spanning tree, taken
in both directions, into a sum along a walk that visits every vertex.

This is Euler's theorem for the directed graph with one arrow in each direction along every edge
(`TauCeti.exists_isEulerianCircuit_iff`). There every vertex has as many incoming as outgoing
arrows, so no condition on the parity of the degrees is needed, in contrast to the closed walks
that cross every edge exactly once.

## Main results

* `SimpleGraph.Preconnected.exists_walk_nodup_darts_and_forall_mem`: a finite connected graph has,
  from every vertex, a closed walk crossing every edge exactly once in each direction.
* `SimpleGraph.Preconnected.mem_support_of_forall_mem_darts`: in a connected graph, a walk crossing
  every edge in each direction visits every vertex.

## References

* G. Tarry, Le problème des labyrinthes, *Nouvelles Annales de Mathématiques* (3) 14 (1895),
  187–190.
* C. Thomassen, Bidirectional retracting-free double tracings and upper embeddability of graphs,
  *Journal of Combinatorial Theory, Series B* 50 (1990), 198–207, for the terminology.
-/

public section

open TauCeti

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- In a connected graph, a walk that crosses every edge in each direction visits every vertex. -/
theorem Preconnected.mem_support_of_forall_mem_darts (hG : G.Preconnected) {u v : V}
    {p : G.Walk u v} (hp : ∀ d, d ∈ p.darts) (w : V) : w ∈ p.support := by
  nontriviality V using Subsingleton.elim w u
  obtain ⟨z, hwz⟩ := hG.exists_adj_of_nontrivial w
  exact p.dart_fst_mem_support_of_mem_darts (hp ⟨(w, z), hwz⟩)

/-- **Every finite connected graph has a bidirectional double tracing**: from every vertex `x`
there is a closed walk that crosses every edge exactly once in each direction. -/
theorem Preconnected.exists_walk_nodup_darts_and_forall_mem [Finite V] (hG : G.Preconnected)
    (x : V) : ∃ p : G.Walk x x, p.darts.Nodup ∧ ∀ d, d ∈ p.darts := by
  classical
  have := Fintype.ofFinite V
  have : Nonempty V := ⟨x⟩
  -- The arrows in both directions along the edges have balanced degrees, by symmetry of adjacency,
  -- and they join any two vertices.
  obtain ⟨s, c, hc⟩ := (exists_isEulerianCircuit_iff (Q := G.AdjHom)).2
    ⟨fun v ↦ by
        simp only [inDegree_eq_sum, outDegree_eq_sum, Fintype.card_eq_nat_card, AdjHom,
          G.adj_comm v],
      fun u v _ _ ↦ Relation.ReflTransGen.mono (fun _ _ h ↦ .inl ⟨⟨h⟩⟩) _ _
        ((reachable_iff_reflTransGen u v).1 (hG u v))⟩
  have hnodup : c.toWalk.darts.Nodup := by
    rw [ArrowWalk.darts_toWalk]
    refine hc.nodup_arrows.map fun ⟨a, b, _⟩ ⟨a', b', _⟩ h ↦ ?_
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using h
    simp [eq_iff_true_of_subsingleton]
  have hmem (d : G.Dart) : d ∈ c.toWalk.darts := by
    rw [ArrowWalk.darts_toWalk]
    exact List.mem_map_of_mem (hc.mem_arrows ⟨d.fst, d.snd, ⟨d.adj⟩⟩)
  -- Start the circuit at `x`.
  have hx := hG.mem_support_of_forall_mem_darts hmem x
  have hr := c.toWalk.rotate_darts x hx
  exact ⟨c.toWalk.rotate x hx, hr.nodup_iff.2 hnodup, fun d ↦ hr.mem_iff.2 (hmem d)⟩

end SimpleGraph
