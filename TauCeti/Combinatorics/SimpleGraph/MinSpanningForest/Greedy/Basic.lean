/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Greedy edge colouring for minimum spanning forests

`SimpleGraph.GreedyColoring` records the blue cut rule and red cycle rule of Tarjan,
*Data Structures and Network Algorithms* (1983), Chapter 6, §6.2.
`SimpleGraph.GreedyColoring.isAcyclic_fromEdgeSet` shows that the blue edges form a forest.
`SimpleGraph.GreedyColoring.subset_edgeSet` and
`SimpleGraph.GreedyColoring.red_subset_edgeSet` place both colours in the graph, and
`SimpleGraph.GreedyColoring.disjoint` says that no blue edge is red.
`SimpleGraph.GreedyColoring.red_of_reachable` permits colouring an edge that is not blue
red when blue edges already connect its ends.
-/

public section

namespace SimpleGraph

variable {V R : Type*} [LE R] {w : Sym2 V → R} {G : SimpleGraph V}

/-- A greedy colouring starts with no coloured edges. It colours a lightest nonred edge leaving
a cut with no blue edge blue, or a heaviest nonblue edge on a red-free cycle red. -/
inductive GreedyColoring (w : Sym2 V → R) (G : SimpleGraph V) :
    Set (Sym2 V) → Set (Sym2 V) → Prop
  | init : GreedyColoring w G ∅ ∅
  | blue {B D : Set (Sym2 V)} (S : Set V) {u v : V} :
      GreedyColoring w G B D → G.Adj u v → u ∈ S → v ∉ S → s(u, v) ∉ D →
      (∀ ⦃x y : V⦄, s(x, y) ∈ B → x ∈ S → y ∈ S) →
      (∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → s(x, y) ∉ D → w s(u, v) ≤ w s(x, y)) →
      GreedyColoring w G (insert s(u, v) B) D
  | red {B D : Set (Sym2 V)} {a : V} (c : G.Walk a a) {e : Sym2 V} :
      GreedyColoring w G B D → c.IsCycle → e ∈ c.edges → e ∉ B →
      (∀ e' ∈ c.edges, e' ∉ D) →
      (∀ e' ∈ c.edges, e' ∉ B → w e' ≤ w e) →
      GreedyColoring w G B (insert e D)

namespace GreedyColoring

variable {B D : Set (Sym2 V)}

/-- In a greedy colouring, the blue edges form an acyclic subgraph of `G`
and no blue edge is red. -/
private theorem blue_invariants (h : GreedyColoring w G B D) :
    (fromEdgeSet B).IsAcyclic ∧ B ⊆ G.edgeSet ∧ Disjoint B D := by
  induction h with
  | init => simp [fromEdgeSet_empty, isAcyclic_bot]
  | @blue B D S u v _ huv hu hv hnD hclosed _ ih =>
    have hnr : ¬ (fromEdgeSet B).Reachable u v := by
      have hstep : (fromEdgeSet B).Adj ≤ fun x y ↦ (x ∈ S) ≤ (y ∈ S) :=
        fun _ _ hadj ↦ hclosed ((fromEdgeSet_adj (s := B)).mp hadj).1
      intro hr
      have hchain := ((fromEdgeSet B).reachable_iff_reflTransGen u v).mp hr
      have hmem : (u ∈ S) ≤ (v ∈ S) := by
        simpa only [Relation.reflTransGen_eq_self] using
          hchain.lift (p := (· ≤ ·)) (· ∈ S) hstep
      exact hv (hmem hu)
    refine ⟨?_, Set.insert_subset_iff.mpr ⟨(mem_edgeSet _).mpr huv, ih.2.1⟩, ?_⟩
    · rw [← Set.singleton_union, fromEdgeSet_union, sup_comm, ← edge]
      exact ih.1.sup_edge_of_not_reachable hnr
    · exact Set.disjoint_insert_left.mpr ⟨hnD, ih.2.2⟩
  | red _ _ _ _ hnB _ _ ih =>
    exact ⟨ih.1, ih.2.1, Set.disjoint_insert_right.mpr ⟨hnB, ih.2.2⟩⟩

/-- In a greedy colouring, the graph formed by the blue edges is acyclic. -/
theorem isAcyclic_fromEdgeSet (h : GreedyColoring w G B D) : (fromEdgeSet B).IsAcyclic :=
  h.blue_invariants.1

/-- In a greedy colouring of `G`, every blue edge is an edge of `G`. -/
theorem subset_edgeSet (h : GreedyColoring w G B D) : B ⊆ G.edgeSet :=
  h.blue_invariants.2.1

/-- In a greedy colouring of `G`, every red edge is an edge of `G`. -/
theorem red_subset_edgeSet (h : GreedyColoring w G B D) : D ⊆ G.edgeSet := by
  induction h with
  | init => exact Set.empty_subset _
  | blue _ _ _ _ _ _ _ _ ih => exact ih
  | red c _ _ he _ _ _ ih =>
    exact Set.insert_subset_iff.mpr ⟨c.edges_subset_edgeSet he, ih⟩

/-- In a greedy colouring, the sets of blue and red edges are disjoint. -/
theorem disjoint (h : GreedyColoring w G B D) : Disjoint B D :=
  h.blue_invariants.2.2

/-- An edge `uv` that is not blue may be coloured red if blue edges join its ends. -/
theorem red_of_reachable [Std.Refl (α := R) (· ≤ ·)] (h : GreedyColoring w G B D)
    {u v : V} (huv : G.Adj u v) (hnB : s(u, v) ∉ B) (hr : (fromEdgeSet B).Reachable u v) :
    GreedyColoring w G B (insert s(u, v) D) := by
  classical
  by_cases heD : s(u, v) ∈ D
  · rwa [Set.insert_eq_of_mem heD]
  have hle : fromEdgeSet B ≤ G :=
    (fromEdgeSet_le (G := G)).mpr (Set.sdiff_subset.trans h.subset_edgeSet)
  have hnF : ¬ (fromEdgeSet B).Adj u v := fun ha ↦ hnB ((fromEdgeSet_adj (s := B)).mp ha).1
  obtain ⟨p, hp⟩ := hr.symm.exists_isPath
  let c := Walk.cons huv (p.mapLe hle)
  have hc : c.IsCycle := hp.cons_mapLe_isCycle hle huv hnF
  have hedge (e : Sym2 V) : e ∈ c.edges ↔ e = s(u, v) ∨ e ∈ p.edges := by
    rw [Walk.edges_cons, Walk.edges_mapLe_eq_edges, List.mem_cons]
  have hpB {e : Sym2 V} (he : e ∈ p.edges) : e ∈ B := by
    have heSet : e ∈ B \ Sym2.diagSet := by
      simpa only [edgeSet_fromEdgeSet] using p.edges_subset_edgeSet he
    exact heSet.1
  refine h.red c hc ((hedge _).mpr (.inl rfl)) hnB ?_ ?_
  · intro e he heRed
    rcases (hedge e).mp he with rfl | he
    · exact heD heRed
    · exact Set.disjoint_left.mp h.disjoint (hpB he) heRed
  · intro e he heB
    rcases (hedge e).mp he with rfl | he
    · exact refl_of (· ≤ ·) _
    · exact (heB (hpB he)).elim

end GreedyColoring

end SimpleGraph
