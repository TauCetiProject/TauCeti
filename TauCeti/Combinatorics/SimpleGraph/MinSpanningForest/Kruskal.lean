/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Kruskal graphs and the cut property

`SimpleGraph.kruskalGraph` retains edges whose endpoints are not joined by a walk using
only earlier edges. The cut property `SimpleGraph.kruskalGraph_adj_of_cut` follows by finding
a boundary dart with `SimpleGraph.Walk.exists_boundary_dart`.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- The graph `G.kruskalGraph lt` retains an edge of `G` exactly when its endpoints are
not joined in the graph obtained by deleting edges not strictly before it under `lt`. -/
def kruskalGraph (G : SimpleGraph V) (lt : Sym2 V → Sym2 V → Prop) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬(G.deleteEdges {e | ¬lt e s(u, v)}).Reachable u v
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, fun hreach ↦ h.2 ?_⟩
    rw [Sym2.eq_swap]
    exact hreach.symm⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- Adjacency in `G.kruskalGraph lt` means adjacency in `G` and no connecting walk
using only edges earlier under `lt`. -/
@[simp] theorem kruskalGraph_adj_iff {G : SimpleGraph V} {lt : Sym2 V → Sym2 V → Prop}
    {u v : V} :
    (G.kruskalGraph lt).Adj u v ↔
      G.Adj u v ∧ ¬(G.deleteEdges {e | ¬lt e s(u, v)}).Reachable u v :=
  Iff.rfl

/-- For an asymmetric relation `lt`, an edge `uv` leaving `S` belongs to `G.kruskalGraph lt`
if it precedes every other edge of `G` leaving `S`. -/
theorem kruskalGraph_adj_of_cut {G : SimpleGraph V} {lt : Sym2 V → Sym2 V → Prop}
    [Std.Asymm lt] {S : Set V} {u v : V} (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S)
    (hfirst : ∀ ⦃x y⦄, G.Adj x y → x ∈ S → y ∉ S → s(x, y) ≠ s(u, v) →
      lt s(u, v) s(x, y)) :
    (G.kruskalGraph lt).Adj u v := by
  refine kruskalGraph_adj_iff.mpr ⟨huv, ?_⟩
  rintro ⟨p⟩
  obtain ⟨⟨⟨x, y⟩, hxy⟩, _, hx, hy⟩ := p.exists_boundary_dart S hu hv
  have hedge : G.Adj x y ∧ lt s(x, y) s(u, v) := by
    simpa only [deleteEdges_adj, Set.mem_ofPred_eq, not_not] using hxy
  have hne : s(x, y) ≠ s(u, v) := by
    intro heq
    have hself : lt s(u, v) s(u, v) := heq ▸ hedge.2
    exact asymm hself hself
  exact asymm (hfirst hedge.1 hx hy hne) hedge.2

end SimpleGraph
