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
finite forest with an edge has a vertex of degree one, so it contains a cycle.

## Main statements

* `SimpleGraph.Walk.IsTrail.even_degree_fromEdgeSet`: every degree of the graph formed by the
  edges of a closed trail is even.
* `SimpleGraph.Walk.IsTrail.even_degree_deleteEdges_iff`: deleting the edges of a closed trail
  keeps the parity of every degree.
* `SimpleGraph.exists_isCycle_of_forall_even_degree`: a finite graph with an edge and even
  degrees contains a cycle.
* `SimpleGraph.forall_even_degree_iff_exists_cycle_partition`: **Veblen's theorem**. Every degree
  of a finite simple graph is even if and only if there is a set of pairwise disjoint sets of
  edges, each the edge set of a cycle, whose union is the edge set.

## References

* Reinhard Diestel, *Graph Theory*, sixth edition, Springer, 2025, Proposition 1.9.1, (ii) and
  (iii), p. 24.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every degree of the graph formed by the edges of a closed trail is even. -/
theorem Walk.IsTrail.even_degree_fromEdgeSet {u : V} {c : G.Walk u u} (hc : c.IsTrail)
    [DecidableRel (fromEdgeSet c.edgeSet).Adj] (v : V) :
    Even ((fromEdgeSet c.edgeSet).degree v) := by
  classical
  have hdiag : c.edgeSet \ Sym2.diagSet = c.edgeSet :=
    sdiff_eq_left.mpr <| Set.disjoint_left.mpr fun e he hd ↦
      G.not_isDiag_of_mem_edgeSet (c.edgeSet_subset_edgeSet he) (Sym2.mem_diagSet.mp hd)
  have hK : ∀ e ∈ c.edges, e ∈ (fromEdgeSet c.edgeSet).edgeSet := fun e he ↦ by
    rw [edgeSet_fromEdgeSet, hdiag]
    exact he
  -- The closed trail, seen in the graph of its own edges, is an Eulerian circuit.
  have hE : (c.transfer _ hK).IsEulerian :=
    (hc.transfer hK).isEulerian_iff.mpr (by rw [edgeSet_transfer, edgeSet_fromEdgeSet, hdiag])
  simpa using hE.even_degree_iff (w := v)

/-- Deleting the edges of a closed trail keeps the parity of every degree. -/
theorem Walk.IsTrail.even_degree_deleteEdges_iff [DecidableRel G.Adj] {u : V} {c : G.Walk u u}
    (hc : c.IsTrail) [DecidableRel (G.deleteEdges c.edgeSet).Adj] (v : V) :
    Even ((G.deleteEdges c.edgeSet).degree v) ↔ Even (G.degree v) := by
  classical
  have hK : fromEdgeSet c.edgeSet ≤ G :=
    (fromEdgeSet_le (G := G)).mpr fun e he ↦ c.edgeSet_subset_edgeSet he.1
  -- `G.deleteEdges s` is by definition `G \ fromEdgeSet s`.
  have hG : G.deleteEdges c.edgeSet ⊔ fromEdgeSet c.edgeSet = G := by
    rw [deleteEdges]
    exact sdiff_sup_cancel hK
  have hsum := degree_sup_of_disjoint (G₁ := G.deleteEdges c.edgeSet)
    (G₂ := fromEdgeSet c.edgeSet) v (by rw [deleteEdges]; exact disjoint_sdiff_self_left)
  have hK' := hc.even_degree_fromEdgeSet v
  -- Degrees as cardinalities of neighbour sets do not depend on the `Fintype` instances.
  simp only [← ncard_neighborSet] at hsum hK' ⊢
  rw [hG] at hsum
  rw [hsum, Nat.even_add]
  exact (iff_true_right hK').symm

/-- A finite graph with an edge whose degrees are all even contains a cycle. -/
theorem exists_isCycle_of_forall_even_degree [DecidableRel G.Adj] (h : ∀ v, Even (G.degree v))
    (hG : G ≠ ⊥) : ∃ (v : V) (c : G.Walk v v), c.IsCycle := by
  refine not_isAcyclic_iff_exists_isCycle.mp fun hac ↦ ?_
  obtain ⟨v, hv⟩ := hac.exists_degree_eq_one_of_ne_bot hG
  have hev := h v
  rw [hv] at hev
  exact Nat.not_even_one hev

omit [Fintype V] in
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

omit [Fintype V] in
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
  · rw [edgeSet_deleteEdges, ← hU]
    ext e
    simp only [Set.mem_sUnion, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨D, ⟨hD, hne⟩, he⟩
      exact ⟨⟨D, hD, he⟩, Set.disjoint_left.mp (hdisj hD hcC hne) he⟩
    · rintro ⟨⟨D, hD, he⟩, hec⟩
      exact ⟨D, ⟨hD, by rintro rfl; exact hec he⟩, he⟩

/-- **Veblen's theorem.** Every degree of a finite simple graph is even if and only if its edge set
is the union of a set of pairwise disjoint edge sets of cycles. -/
theorem forall_even_degree_iff_exists_cycle_partition (G : SimpleGraph V) [DecidableRel G.Adj] :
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
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges (Walk.edges_eq_nil.not.mpr hc.not_nil)
      rw [← hn, edgeSet_deleteEdges]
      exact Set.ncard_lt_ncard (c.edgeSet_subset_edgeSet.sdiff_ssubset_of_nonempty ⟨e, he⟩)
    rw [← ih _ hlt _ rfl]
    exact forall_congr' fun v ↦ (hc.isTrail.even_degree_deleteEdges_iff v).symm
  constructor
  · intro h
    obtain ⟨u, c, hc⟩ := exists_isCycle_of_forall_even_degree h hG
    obtain ⟨C, hC, hdisj, hU⟩ := (hstep hc).mp h
    exact exists_cycle_partition_of_deleteEdges hc hC hdisj hU
  · rintro ⟨C, hC, hdisj, hU⟩
    obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hG
    obtain ⟨D, hD, heD⟩ := Set.mem_sUnion.mp (by rw [hU]; exact he)
    obtain ⟨u, c, hc, rfl⟩ := hC D hD
    exact (hstep hc).mpr (exists_cycle_partition_deleteEdges hC hdisj hU hD)

end SimpleGraph
