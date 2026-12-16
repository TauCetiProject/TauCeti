/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Leaving a walk along an unused edge

If a walk `q` starts at a vertex of a walk `p` and uses an edge that `p` does not use, then `q`
leaves the edges of `p` somewhere: some vertex of `p` has an edge of the graph at it that is not
an edge of `p` (`SimpleGraph.Walk.exists_adj_notMem_edges`). This is the step that finds an unused
edge at a vertex of a trail when a trail is lengthened edge by edge, as in the proof of Euler's
theorem.
-/

public section

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

/-- A walk that starts at a vertex of `p` and uses an edge outside `p` leaves the vertices of `p`
along an edge outside `p`: some vertex of `p` has an edge of `G` at it that is not an edge
of `p`. -/
theorem exists_adj_notMem_edges {u v : V} (p : G.Walk u v) {a b : V}
    (q : G.Walk a b) (ha : a ∈ p.support) (hq : ∃ e ∈ q.edges, e ∉ p.edges) :
    ∃ x ∈ p.support, ∃ y, G.Adj x y ∧ s(x, y) ∉ p.edges := by
  induction q with
  | nil => simp at hq
  | @cons a c b h q ih =>
    by_cases hac : s(a, c) ∈ p.edges
    · refine ih (p.snd_mem_support_of_mem_edges hac) ?_
      obtain ⟨e, he, hep⟩ := hq
      rcases List.mem_cons.mp (edges_cons h q ▸ he) with rfl | he
      · exact absurd hac hep
      · exact ⟨e, he, hep⟩
    · exact ⟨a, ha, c, h, hac⟩

end SimpleGraph.Walk
