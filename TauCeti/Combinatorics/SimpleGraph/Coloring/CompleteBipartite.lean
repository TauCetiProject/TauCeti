/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic

import TauCeti.Combinatorics.Graph.Matching.EdgeColoring
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Colouring complete bipartite graphs

The complete bipartite graph `K_{a,b}` has chromatic number two when both sides are nonempty
(Mathlib's `SimpleGraph.CompleteBipartiteGraph.chromaticNumber`). This file computes the two
other colouring invariants that the degree bounds compare it with.

* `SimpleGraph.isLeast_forall_exists_card_le_completeBipartiteGraph`: the least `k` such that
  every nonempty finite set of vertices contains a vertex with at most `k` neighbours in that set
  is `min a b`. This is the quantity in the Szekeres–Wilf bound
  `SimpleGraph.colorable_succ_of_forall_exists_card_le`; for the star `K_{1,b}` it is `1`, far
  below the maximum degree `b`.
* `SimpleGraph.chromaticIndex_completeBipartiteGraph`: when both sides are nonempty, the
  chromatic index of `K_{a,b}` is `max a b`. This is the case of Kőnig's line-colouring theorem
  `SimpleGraph.IsBipartite.chromaticIndex_eq_maxDegree` for complete bipartite graphs, where the
  lower bound of Vizing's theorem is attained.

## References

* G. Szekeres and H. S. Wilf, *An inequality for the chromatic number of a graph*,
  J. Combin. Theory 4 (1968), 1–3.
* D. Kőnig, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*,
  Math. Ann. 77 (1916), 453–465.
* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, 1976, Exercise 8.1.5 and
  §6.1.
-/

public section

open Finset

namespace SimpleGraph

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The least `k` such that every nonempty finite set of vertices of `K_{a,b}` contains a vertex
with at most `k` neighbours in that set is `min a b`. -/
theorem isLeast_forall_exists_card_le_completeBipartiteGraph :
    IsLeast {k : ℕ | ∀ s : Finset (α ⊕ β), s.Nonempty →
      ∃ x ∈ s, #{y ∈ s | (completeBipartiteGraph α β).Adj x y} ≤ k}
      (min (Fintype.card α) (Fintype.card β)) := by
  refine ⟨fun s hs ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases h : ∃ x ∈ s,
        (completeBipartiteGraph α β).degree x ≤ min (Fintype.card α) (Fintype.card β)
    · obtain ⟨x, hx, hle⟩ := h
      exact ⟨x, hx, (card_filter_adj_le_degree x s).trans hle⟩
    · -- Otherwise `s` lies in the side of larger degree, so it spans no edge.
      push Not at h
      obtain ⟨x, hx⟩ := hs
      refine ⟨x, hx, (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun y hy hxy ↦ ?_)).trans_le
        (Nat.zero_le _)⟩
      have hx' := h x hx
      have hy' := h y hy
      rcases x with a | b <;> rcases y with a' | b' <;> simp_all <;> omega
  · rcases isEmpty_or_nonempty α with _ | _
    · simp
    rcases isEmpty_or_nonempty β with _ | _
    · simp
    -- Every vertex of the whole vertex set has at least `min a b` neighbours.
    obtain ⟨x, -, hx⟩ := hk univ univ_nonempty
    rw [← neighborFinset_eq_filter, card_neighborFinset_eq_degree] at hx
    rcases x with a | b <;> simp at hx <;> omega

/-- When both sides are nonempty, the chromatic index of `K_{a,b}` is `max a b`. -/
@[simp]
theorem chromaticIndex_completeBipartiteGraph [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).chromaticIndex =
      ↑(max (Fintype.card α) (Fintype.card β)) := by
  rw [(IsBipartite.completeBipartiteGraph α β).chromaticIndex_eq_maxDegree,
    maxDegree_completeBipartiteGraph]

end SimpleGraph
