/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Trails
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Graphs with even degrees and cycle partitions

Every degree of a finite simple graph is even exactly when its edge set is the disjoint union of
the edge sets of cycles (Veblen's theorem). The two directions rest on one step: deleting the
edges of a closed trail keeps the parity of every degree, because the edges of a closed trail form
a graph with even degrees. A finite graph with an edge and even degrees is not a forest, as a
finite forest with an edge has a vertex of degree one, so it contains a cycle. For a trail that
is not closed, the parity changes exactly at its two ends; this is what the proof of Euler's
theorem on Eulerian trails uses.

## Main statements

* `SimpleGraph.Walk.IsTrail.even_degree_fromEdgeSet_iff`: in the graph formed by the edges of a
  trail, the vertices of odd degree are the two ends of the trail, if it is not closed.
* `SimpleGraph.Walk.IsTrail.even_degree_deleteEdges_iff`: deleting the edges of a trail changes
  the parity of the degree exactly at its two ends, if it is not closed.
* `SimpleGraph.forall_even_degree_iff_exists_cycle_partition`: **Veblen's theorem**. Every degree
  of a finite simple graph is even if and only if there is a set of pairwise disjoint sets of
  edges, each the edge set of a cycle, whose union is the edge set.
* `SimpleGraph.exists_isCycle_mem_edges_of_forall_even_degree`: if every degree of a finite simple
  graph is even, every edge lies on a cycle.

## References

* Reinhard Diestel, *Graph Theory*, sixth edition, Springer, 2025, Proposition 1.9.1, (ii) and
  (iii), p. 24.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- In the graph formed by the edges of a trail from `u` to `v`, a vertex has even degree exactly
when it is not an end of the trail, or the trail is closed. -/
theorem Walk.IsTrail.even_degree_fromEdgeSet_iff {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    (w : V) [Fintype ((fromEdgeSet p.edgeSet).neighborSet w)] :
    Even ((fromEdgeSet p.edgeSet).degree w) ↔ (u ≠ v → w ≠ u ∧ w ≠ v) := by
  classical
  -- `p` is an Eulerian trail of the graph formed by its own edges.
  have hE : ∀ e ∈ p.edges, e ∈ (fromEdgeSet p.edgeSet).edgeSet := fun e he ↦ by
    rwa [edgeSet_fromEdgeSet_of_subset p.edgeSet_subset_edgeSet]
  have hEul : (p.transfer _ hE).IsEulerian := (hp.transfer hE).isEulerian_iff.mpr <| by
    rw [Walk.edgeSet_transfer, edgeSet_fromEdgeSet_of_subset p.edgeSet_subset_edgeSet]
  exact hEul.even_degree_iff

/-- Deleting the edges of a trail from `u` to `v` changes the parity of the degree exactly at the
ends of the trail, when they differ. -/
theorem Walk.IsTrail.even_degree_deleteEdges_iff {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    (w : V) [Fintype (G.neighborSet w)] [Fintype ((G.deleteEdges p.edgeSet).neighborSet w)] :
    Even ((G.deleteEdges p.edgeSet).degree w) ↔ (Even (G.degree w) ↔ (u ≠ v → w ≠ u ∧ w ≠ v)) := by
  -- The neighbour set of `w` in the graph of the edges of `p` lies in the finite one of `G`.
  have : Fintype ((fromEdgeSet p.edgeSet).neighborSet w) :=
    ((G.neighborSet w).toFinite.subset (neighborSet_mono
      ((fromEdgeSet_le (G := G)).mpr fun e he ↦ p.edgeSet_subset_edgeSet he.1) w)).fintype
  rw [← degree_deleteEdges_add_degree_fromEdgeSet p.edgeSet_subset_edgeSet, Nat.even_add,
    hp.even_degree_fromEdgeSet_iff]
  tauto

/-- A cycle partition of `G.deleteEdges c.edgeSet` together with the edge set of the cycle `c`
is a cycle partition of `G`. -/
private theorem exists_cycle_partition_of_deleteEdges {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {C : Set (Set (Sym2 V))}
    (hC : ∀ D ∈ C, ∃ (v : V) (d : (G.deleteEdges c.edgeSet).Walk v v), d.IsCycle ∧ d.edgeSet = D)
    (hdisj : C.PairwiseDisjoint id) (hU : ⋃₀ C = (G.deleteEdges c.edgeSet).edgeSet) :
    ∃ C : Set (Set (Sym2 V)),
      (∀ D ∈ C, ∃ (v : V) (d : G.Walk v v), d.IsCycle ∧ d.edgeSet = D) ∧
        C.PairwiseDisjoint id ∧ ⋃₀ C = G.edgeSet := by
  have hsub {D : Set (Sym2 V)} (hD : D ∈ C) : D ⊆ G.edgeSet \ c.edgeSet := by
    rw [← edgeSet_deleteEdges, ← hU]
    exact Set.subset_sUnion_of_mem hD
  refine ⟨insert c.edgeSet C, ?_, ?_, ?_⟩
  · rintro D (rfl | hD)
    · exact ⟨u, c, hc, rfl⟩
    · obtain ⟨v, d, hd, rfl⟩ := hC D hD
      exact ⟨v, d.mapLe (G.deleteEdges_le _), hd.mapLe _, Walk.edgeSet_mapLe_eq_edgeSet _ _⟩
  · exact hdisj.insert fun D hD _ ↦ Set.disjoint_left.mpr fun e he heD ↦ (hsub hD heD).2 he
  · rw [Set.sUnion_insert, hU, edgeSet_deleteEdges,
      Set.union_sdiff_cancel c.edgeSet_subset_edgeSet]

/-- Removing the edge set of a cycle `c` from a cycle partition of `G` that contains it gives a
cycle partition of `G.deleteEdges c.edgeSet`. -/
private theorem exists_cycle_partition_deleteEdges {C : Set (Set (Sym2 V))}
    (hC : ∀ D ∈ C, ∃ (v : V) (d : G.Walk v v), d.IsCycle ∧ d.edgeSet = D)
    (hdisj : C.PairwiseDisjoint id) (hU : ⋃₀ C = G.edgeSet) {u : V} {c : G.Walk u u}
    (hcC : c.edgeSet ∈ C) :
    ∃ C : Set (Set (Sym2 V)),
      (∀ D ∈ C, ∃ (v : V) (d : (G.deleteEdges c.edgeSet).Walk v v), d.IsCycle ∧ d.edgeSet = D) ∧
        C.PairwiseDisjoint id ∧ ⋃₀ C = (G.deleteEdges c.edgeSet).edgeSet := by
  refine ⟨C \ {c.edgeSet}, ?_, hdisj.subset Set.sdiff_subset, ?_⟩
  · rintro D ⟨hD, hne⟩
    obtain ⟨v, d, hd, rfl⟩ := hC D hD
    have hE : ∀ e ∈ d.edges, e ∈ (G.deleteEdges c.edgeSet).edgeSet := fun e he ↦ by
      rw [edgeSet_deleteEdges]
      exact ⟨d.edges_subset_edgeSet he, Set.disjoint_left.mp (hdisj hD hcC hne) he⟩
    exact ⟨v, d.transfer _ hE, hd.transfer hE, Walk.edgeSet_transfer _ hE⟩
  · rw [edgeSet_deleteEdges, ← hU, Set.sUnion_eq_biUnion, Set.sUnion_eq_biUnion]
    have h := Set.biUnion_sdiff_biUnion_eq (s := C) (t := {c.edgeSet}) (f := id)
      (by rwa [Set.union_singleton, Set.insert_eq_of_mem hcC])
    simpa using h.symm

/-- **Veblen's theorem.** Every degree of a finite simple graph is even if and only if its edge set
is the union of a set of pairwise disjoint edge sets of cycles. -/
theorem forall_even_degree_iff_exists_cycle_partition [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∀ v, Even (G.degree v)) ↔
      ∃ C : Set (Set (Sym2 V)),
        (∀ D ∈ C, ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.edgeSet = D) ∧
        C.PairwiseDisjoint id ∧ ⋃₀ C = G.edgeSet := by
  classical
  induction hn : G.edgeSet.ncard using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_cases hG : G = ⊥
  · subst hG
    exact iff_of_true (fun v ↦ by simp) ⟨∅, by simp, Set.pairwiseDisjoint_empty, by simp⟩
  -- Deleting the edges of a cycle `c` leaves fewer edges, and the same parities of degrees.
  have hstep {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
      (∀ v, Even (G.degree v)) ↔ ∃ C : Set (Set (Sym2 V)),
        (∀ D ∈ C, ∃ (v : V) (d : (G.deleteEdges c.edgeSet).Walk v v),
          d.IsCycle ∧ d.edgeSet = D) ∧
        C.PairwiseDisjoint id ∧ ⋃₀ C = (G.deleteEdges c.edgeSet).edgeSet := by
    have hlt : (G.deleteEdges c.edgeSet).edgeSet.ncard < n := by
      rw [← hn, edgeSet_deleteEdges]
      exact Set.ncard_lt_ncard (c.edgeSet_subset_edgeSet.sdiff_ssubset_of_nonempty
        (Set.ne_empty_iff_nonempty.mp (Walk.edgeSet_eq_empty.not.mpr hc.not_nil)))
    rw [← ih _ hlt _ rfl]
    exact forall_congr' fun v ↦ by simp [hc.isTrail.even_degree_deleteEdges_iff v]
  constructor
  · intro h
    obtain ⟨u, c, hc⟩ := exists_isCycle_of_forall_degree_ne_one
      (fun v hv ↦ Nat.not_even_one (by rw [← hv]; exact h v)) hG
    obtain ⟨C, hC, hdisj, hU⟩ := (hstep hc).mp h
    exact exists_cycle_partition_of_deleteEdges hc hC hdisj hU
  · rintro ⟨C, hC, hdisj, hU⟩
    obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hG
    obtain ⟨D, hD, heD⟩ := Set.mem_sUnion.mp (by rw [hU]; exact he)
    obtain ⟨u, c, hc, rfl⟩ := hC D hD
    exact (hstep hc).mpr (exists_cycle_partition_deleteEdges hC hdisj hU hD)

/-- If every degree of a finite simple graph is even, every edge lies on a cycle, which can be
taken to start at either end of the edge. -/
theorem exists_isCycle_mem_edges_of_forall_even_degree [Fintype V] [DecidableRel G.Adj]
    (h : ∀ v, Even (G.degree v)) {x y : V} (hxy : G.Adj x y) :
    ∃ c : G.Walk x x, c.IsCycle ∧ s(x, y) ∈ c.edges := by
  classical
  obtain ⟨C, hC, -, hU⟩ := (G.forall_even_degree_iff_exists_cycle_partition).mp h
  obtain ⟨D, hD, hxyD⟩ := Set.mem_sUnion.mp (hU ▸ hxy : s(x, y) ∈ ⋃₀ C)
  obtain ⟨u, c, hc, rfl⟩ := hC D hD
  have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges hxyD
  exact ⟨c.rotate x hx, hc.rotate hx, (c.rotate_edges x hx).mem_iff.mpr hxyD⟩

end SimpleGraph
