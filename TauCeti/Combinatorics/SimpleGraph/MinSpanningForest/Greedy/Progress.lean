/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Lemmas
public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Greedy.Basic

/-!
# Progress of greedy edge colourings

Every incomplete greedy colouring of a graph with finitely many edges admits a blue or red
step on an uncoloured edge. Consequently, every greedy colouring extends to a complete one
without changing any earlier colour choice. On a finite vertex type, combined with the optimality
theorem, completion gives a minimum spanning forest.

The rules are Tarjan's blue and red rules from *Data Structures and Network Algorithms*
(1983), Chapter 6, §6.1. Progress needs only a linear order on weights: a least-weight
uncoloured edge can be coloured red if its ends are already joined by blue edges, and blue
otherwise, using the blue component of one end as the cut.
This is Kruskal's edge-selection strategy.

## References

* Joseph B. Kruskal, *On the shortest spanning subtree of a graph and the traveling salesman
  problem*, Proc. Amer. Math. Soc. 7 (1956), 48–50.
-/

public section

namespace SimpleGraph.GreedyColoring

variable {V R : Type*} [LinearOrder R] {w : Sym2 V → R} {G : SimpleGraph V}
  [Finite G.edgeSet] {B D : Set (Sym2 V)}

/-- An incomplete greedy colouring admits a blue or red step on an uncoloured edge.
Only the edge set needs to be finite, and no additive structure on weights is required. -/
theorem exists_step (h : GreedyColoring w G B D) (hincomplete : ¬ G.edgeSet ⊆ B ∪ D) :
    ∃ e ∈ G.edgeSet \ (B ∪ D),
      GreedyColoring w G (insert e B) D ∨ GreedyColoring w G B (insert e D) := by
  classical
  have hfinite : (G.edgeSet \ (B ∪ D)).Finite := (Set.toFinite G.edgeSet).sdiff
  have hnonempty : (G.edgeSet \ (B ∪ D)).Nonempty :=
    Set.sdiff_nonempty.mpr hincomplete
  obtain ⟨e, he, hmin⟩ := Set.exists_min_image _ w hfinite hnonempty
  induction e using Sym2.inductionOn with
  | mk u v =>
    have huv : G.Adj u v := (mem_edgeSet G).mp he.1
    have hnB : s(u, v) ∉ B := fun hb ↦ he.2 (.inl hb)
    have hnD : s(u, v) ∉ D := fun hd ↦ he.2 (.inr hd)
    refine ⟨s(u, v), he, ?_⟩
    by_cases hr : (fromEdgeSet B).Reachable u v
    · exact .inr (h.red_of_reachable huv hnB hr)
    · have hclosed : ∀ ⦃x y : V⦄, s(x, y) ∈ B →
          (fromEdgeSet B).Reachable u x → (fromEdgeSet B).Reachable u y := by
        intro x y hxy hx
        have hxyG : G.Adj x y := (mem_edgeSet G).mp (h.subset_edgeSet hxy)
        exact hx.trans (Adj.reachable ((fromEdgeSet_adj (s := B)).mpr ⟨hxy, hxyG.ne⟩))
      refine .inl (h.blue {x | (fromEdgeSet B).Reachable u x} huv
        (Reachable.refl _) hr hnD hclosed ?_)
      intro x y hxy hx hy hxyD
      apply hmin _ ⟨(mem_edgeSet G).mpr hxy, ?_⟩
      rintro (hxyB | hxyD')
      · exact hy (hclosed hxyB hx)
      · exact hxyD hxyD'

/-- Every greedy colouring of a graph with finitely many edges extends to a complete greedy
colouring while retaining every blue and red edge. -/
theorem exists_complete (h : GreedyColoring w G B D) :
    ∃ B' D', GreedyColoring w G B' D' ∧ B ⊆ B' ∧ D ⊆ D' ∧ G.edgeSet = B' ∪ D' := by
  classical
  generalize hn : (G.edgeSet \ (B ∪ D)).ncard = n
  induction n using Nat.strong_induction_on generalizing B D with
  | ind n ih =>
    by_cases hcomplete : G.edgeSet ⊆ B ∪ D
    · exact ⟨B, D, h, Set.Subset.rfl, Set.Subset.rfl,
        hcomplete.antisymm (Set.union_subset h.subset_edgeSet h.red_subset_edgeSet)⟩
    obtain ⟨e, he, hstep⟩ := h.exists_step hcomplete
    have hlt : (G.edgeSet \ insert e (B ∪ D)).ncard < n := by
      rw [← hn, ← Set.union_singleton, ← Set.sdiff_sdiff]
      exact Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite G.edgeSet).sdiff
    rcases hstep with hblue | hred
    · rw [← Set.insert_union] at hlt
      obtain ⟨B', D', h', hB, hD, hcomplete⟩ := ih _ hlt hblue rfl
      exact ⟨B', D', h', (Set.subset_insert _ _).trans hB, hD, hcomplete⟩
    · rw [← Set.union_insert] at hlt
      obtain ⟨B', D', h', hB, hD, hcomplete⟩ := ih _ hlt hred rfl
      exact ⟨B', D', h', hB, (Set.subset_insert _ _).trans hD, hcomplete⟩

end SimpleGraph.GreedyColoring
