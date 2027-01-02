/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Basic
public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Greedy.Basic

/-!
# Optimality of greedy edge colourings

On a finite vertex type, every greedy colouring extends to a minimum spanning forest containing
all blue edges and no red edges. Consequently, when every edge has been coloured, the blue graph is
a minimum spanning forest. The weights may lie in any linearly ordered commutative monoid with
monotone addition; cancellation is not required, and the graph need not be connected.

The invariant is Tarjan's blue and red rule theorem, from *Data Structures and Network
Algorithms* (1983), Chapter 6, §6.1, Theorem 6.1, stated there for connected graphs. Its proof
exchanges an edge across the blue rule's cut or along the red rule's cycle, preserving all earlier
colour choices.
-/

public section

namespace SimpleGraph.GreedyColoring

variable {V R : Type*} [Finite V] [AddCommMonoid R] [LinearOrder R]
  [IsOrderedAddMonoid R] {w : Sym2 V → R} {G : SimpleGraph V}
  {B D : Set (Sym2 V)}

/-- **The greedy theorem.** Every greedy edge colouring of a finite graph extends to a
minimum spanning forest containing every blue edge and no red edge. -/
theorem exists_isMinSpanningForest (h : GreedyColoring w G B D) :
    ∃ F, IsMinSpanningForest w F G ∧ B ⊆ F.edgeSet ∧ Disjoint F.edgeSet D := by
  induction h with
  | init =>
    obtain ⟨F, hF⟩ := SimpleGraph.exists_isMinSpanningForest w G
    exact ⟨F, hF, Set.empty_subset _, Set.disjoint_empty _⟩
  | blue S _ huv hu hv hnD hclosed hmin ih =>
    obtain ⟨F, hF, hB, hD⟩ := ih
    exact hF.exists_of_cut_of_subset_of_disjoint hB hD huv hu hv hnD hclosed hmin
  | red c _ hc he hnB hnoRed hmax ih =>
    obtain ⟨F, hF, hB, hD⟩ := ih
    exact hF.exists_of_cycle_of_subset_of_disjoint hB hD hc he hnB hnoRed hmax

/-- On a finite vertex type, if every edge of a greedy colouring is blue or red, the blue graph is
a minimum spanning forest. -/
theorem isMinSpanningForest_fromEdgeSet (h : GreedyColoring w G B D)
    (hcomplete : G.edgeSet ⊆ B ∪ D) : IsMinSpanningForest w (fromEdgeSet B) G := by
  obtain ⟨F, hF, hB, hD⟩ := h.exists_isMinSpanningForest
  have hFB : F.edgeSet = B := by
    refine Set.Subset.antisymm ?_ hB
    intro e he
    rcases hcomplete (edgeSet_mono hF.isSpanningForest.le he) with hblue | hred
    · exact hblue
    · exact (Set.disjoint_left.mp hD he hred).elim
  rwa [← hFB, fromEdgeSet_edgeSet]

end SimpleGraph.GreedyColoring
