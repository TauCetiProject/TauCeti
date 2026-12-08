/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Kruskal's construction and the cut property

`SimpleGraph.kruskalForest` models Kruskal's edge selection for a strict total edge order,
such as a tie-broken weight order. It is defined for arbitrary relations, for which the
result need not be acyclic. The cut property `SimpleGraph.kruskalForest_adj_of_cut` identifies
edges selected by this construction and is a step toward minimum spanning forest correctness.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- The graph `G.kruskalForest lt` retains an edge of `G` exactly when its endpoints are
not joined in the graph obtained by deleting edges not strictly before it under `lt`.
No order assumptions are imposed on `lt`; the result need not be a forest. -/
def kruskalForest (G : SimpleGraph V) (lt : Sym2 V → Sym2 V → Prop) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬(G.deleteEdges {e | ¬lt e s(u, v)}).Reachable u v
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, fun hreach ↦ h.2 ?_⟩
    rw [Sym2.eq_swap]
    exact hreach.symm⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- Adjacency in `G.kruskalForest lt` means adjacency in `G` and no connecting walk
using only edges earlier under `lt`. -/
@[simp] theorem kruskalForest_adj {G : SimpleGraph V} {lt : Sym2 V → Sym2 V → Prop}
    {u v : V} :
    (G.kruskalForest lt).Adj u v ↔
      G.Adj u v ∧ ¬(G.deleteEdges {e | ¬lt e s(u, v)}).Reachable u v :=
  Iff.rfl

/-- Every edge selected by `G.kruskalForest lt` is an edge of `G`. -/
theorem kruskalForest_le (G : SimpleGraph V) (lt : Sym2 V → Sym2 V → Prop) :
    G.kruskalForest lt ≤ G :=
  fun _ _ h ↦ (kruskalForest_adj.mp h).1

/-- An edge `uv` leaving `S` belongs to `G.kruskalForest lt` if no edge of `G`
leaving `S` precedes it. This allows ties and requires no order assumptions on `lt`. -/
theorem kruskalForest_adj_of_forall_not_lt {G : SimpleGraph V} {lt : Sym2 V → Sym2 V → Prop}
    {S : Set V} {u v : V} (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S)
    (hmin : ∀ ⦃x y⦄, G.Adj x y → x ∈ S → y ∉ S → ¬lt s(x, y) s(u, v)) :
    (G.kruskalForest lt).Adj u v := by
  refine kruskalForest_adj.mpr ⟨huv, ?_⟩
  rintro ⟨p⟩
  obtain ⟨⟨⟨x, y⟩, hxy⟩, _, hx, hy⟩ := p.exists_boundary_dart S hu hv
  have hedge : G.Adj x y ∧ lt s(x, y) s(u, v) := by
    simpa only [deleteEdges_adj, Set.mem_ofPred_eq, not_not] using hxy
  exact hmin hedge.1 hx hy hedge.2

/-- For an asymmetric relation `lt`, an edge `uv` leaving `S` belongs to `G.kruskalForest lt`
if it precedes every other edge of `G` leaving `S`. -/
theorem kruskalForest_adj_of_cut {G : SimpleGraph V} {lt : Sym2 V → Sym2 V → Prop}
    [Std.Asymm lt] {S : Set V} {u v : V} (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S)
    (hfirst : ∀ ⦃x y⦄, G.Adj x y → x ∈ S → y ∉ S → s(x, y) ≠ s(u, v) →
      lt s(u, v) s(x, y)) :
    (G.kruskalForest lt).Adj u v := by
  refine kruskalForest_adj_of_forall_not_lt huv hu hv ?_
  intro x y hxy hx hy hlt
  have hne : s(x, y) ≠ s(u, v) := by
    intro heq
    have hself : lt s(u, v) s(u, v) := heq ▸ hlt
    exact asymm hself hself
  exact asymm (hfirst hxy hx hy hne) hlt

end SimpleGraph
