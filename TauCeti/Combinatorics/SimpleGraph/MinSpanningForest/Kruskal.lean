/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Optimality
public import TauCeti.Order.WellFounded.Basic

/-!
# Kruskal's forest

`SimpleGraph.kruskalForest G lt` models Kruskal's edge selection: it keeps an edge `uv` of `G`
exactly when `u` and `v` are not joined by edges of `G` before `uv` under the relation `lt` on
`Sym2 V`. It is defined for arbitrary relations, for which the result need not be acyclic.

For a strict total order `lt` the graph is acyclic, since the last edge of a cycle has its ends
joined by the earlier ones. For a well-order, for instance a strict total order on a finite type,
it is a spanning forest of `G`, and it is the only spanning forest whose forest paths between the
ends of a non-forest edge `uv` consist of edges before `uv`. When the order refines the weights,
that is, lighter edges of `G` come first, this path condition yields the cycle optimality
criterion, so Kruskal's forest is a minimum spanning forest. The cut property with ties broken by
`lt` needs neither an order nor finiteness: an edge of `G` leaving a set `S` of vertices that comes
before every other edge leaving `S` is selected.

## Main results

* `SimpleGraph.kruskalForest_adj_of_cut`: the cut property with ties broken by `lt`.
* `SimpleGraph.reachable_kruskalForest_deleteEdges_iff`: for a transitive well-founded `lt`, the
  edges of Kruskal's forest before any `e` join the same vertices as the edges of `G` before `e`.
* `SimpleGraph.isAcyclic_kruskalForest`: for a strict total order, Kruskal's forest is acyclic.
* `SimpleGraph.isSpanningForest_kruskalForest`: for a well-order, it is a spanning forest.
* `SimpleGraph.IsSpanningForest.eq_kruskalForest_iff`: it is the only spanning forest whose forest
  paths precede the non-forest edges joining their ends.
* `SimpleGraph.isMinSpanningForest_kruskalForest`: **Kruskal's theorem.** On a finite vertex type,
  for a strict total order in which lighter edges of `G` come first, Kruskal's forest is a
  minimum spanning forest.

## References

* Joseph B. Kruskal, *On the shortest spanning subtree of a graph and the traveling salesman
  problem*, Proc. Amer. Math. Soc. 7 (1956), 48–50.
* Alexander Schrijver, *A Course in Combinatorial Optimization*, lecture notes, 2017,
  Corollary 1.12a, for connected graphs with real weights.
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

/-- The ends of an edge `uv` of `G` rejected by `G.kruskalForest lt` are joined by edges of `G`
before `uv`. -/
theorem reachable_deleteEdges_of_not_kruskalForest_adj {G : SimpleGraph V}
    {lt : Sym2 V → Sym2 V → Prop} {u v : V} (h : G.Adj u v)
    (hK : ¬(G.kruskalForest lt).Adj u v) :
    (G.deleteEdges {e | ¬lt e s(u, v)}).Reachable u v :=
  not_not.mp fun hr ↦ hK (kruskalForest_adj.mpr ⟨h, hr⟩)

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

section Order

variable {G : SimpleGraph V} {lt : Sym2 V → Sym2 V → Prop} {u v : V}

/-- If the ends of every edge of `G₁` are joined in `G₂`, then so are any two vertices joined in
`G₁`. -/
private theorem reachable_of_forall_adj_reachable {G₁ G₂ : SimpleGraph V}
    (h : ∀ ⦃a b⦄, G₁.Adj a b → G₂.Reachable a b) (huv : G₁.Reachable u v) :
    G₂.Reachable u v := by
  rw [reachable_iff_reflTransGen] at huv ⊢
  exact Relation.ReflTransGen.lift' id
    (fun a b hab ↦ (reachable_iff_reflTransGen a b).mp (h hab)) _ _ huv

/-- For a transitive well-founded relation `lt` and any `e`, the edges of `G.kruskalForest lt`
before `e` join the same vertices as the edges of `G` before `e`. -/
theorem reachable_kruskalForest_deleteEdges_iff [IsTrans (Sym2 V) lt] [WellFounded lt]
    (e : Sym2 V) :
    ((G.kruskalForest lt).deleteEdges {e' | ¬lt e' e}).Reachable u v ↔
      (G.deleteEdges {e' | ¬lt e' e}).Reachable u v := by
  refine ⟨Reachable.mono (deleteEdges_mono (kruskalForest_le G lt)), ?_⟩
  induction e using (‹WellFounded lt›).induction generalizing u v with
  | _ e ih =>
    refine reachable_of_forall_adj_reachable fun a b hab ↦ ?_
    obtain ⟨hab, hlt⟩ := deleteEdges_adj.mp hab
    simp only [Set.mem_ofPred_eq, not_not] at hlt
    by_cases hK : (G.kruskalForest lt).Adj a b
    · exact (deleteEdges_adj.mpr ⟨hK, by simpa using hlt⟩).reachable
    · -- The ends of a rejected edge `ab` are joined by edges before `ab`, hence before `e`.
      refine (ih _ hlt (reachable_deleteEdges_of_not_kruskalForest_adj hab hK)).mono
        (deleteEdges_anti ?_)
      exact fun _ he' h ↦ he' (_root_.trans h hlt)

/-- For a strict total order `lt`, the graph `G.kruskalForest lt` is acyclic. No finiteness is
assumed. -/
theorem isAcyclic_kruskalForest [IsStrictTotalOrder (Sym2 V) lt] :
    (G.kruskalForest lt).IsAcyclic := by
  intro a c hc
  -- The edges of the cycle `c` have an `lt`-greatest element `s(x, y)`.
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ (Walk.edges_eq_nil.not.mpr hc.not_nil)
  obtain ⟨⟨e, he⟩, -, hmax⟩ := c.edges.finite_toSet.wellFoundedOn (r := Function.swap lt)
    |>.has_min Set.univ ⟨⟨e₀, he₀⟩, trivial⟩
  induction e using Sym2.ind with
  | _ x y =>
    -- The other edges of `c` join `x` to `y`, and all of them precede `s(x, y)`.
    set H := fromEdgeSet c.edgeSet
    have hH : ∀ e ∈ c.edges, e ∈ H.edgeSet := fun e he ↦ by
      rw [edgeSet_fromEdgeSet]
      exact ⟨he, (G.kruskalForest lt).not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet he)⟩
    obtain ⟨-, ⟨q⟩⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mpr
      ⟨a, c.transfer H hH, hc.transfer hH, by rwa [Walk.edges_transfer]⟩
    refine (kruskalForest_adj.mp (c.adj_of_mem_edges he)).2 (q.reachable.mono fun a' b' h ↦ ?_)
    obtain ⟨hH', hne⟩ := deleteEdges_adj.mp h
    have hmem : s(a', b') ∈ c.edges := ((fromEdgeSet_adj _).mp hH').1
    refine deleteEdges_adj.mpr ⟨kruskalForest_le G lt (c.adj_of_mem_edges hmem), ?_⟩
    simp only [Set.mem_ofPred_eq, not_not]
    rcases trichotomous_of lt s(a', b') s(x, y) with hlt | heq | hgt
    · exact hlt
    · exact absurd heq hne
    · exact absurd hgt (hmax ⟨_, hmem⟩ trivial)

/-- For a transitive well-founded relation `lt`, two vertices are joined in
`G.kruskalForest lt` exactly when they are joined in `G`. -/
@[simp]
theorem reachable_kruskalForest_iff [IsTrans (Sym2 V) lt] [WellFounded lt] :
    (G.kruskalForest lt).Reachable u v ↔ G.Reachable u v := by
  refine ⟨Reachable.mono (kruskalForest_le G lt),
    reachable_of_forall_adj_reachable fun a b hab ↦ ?_⟩
  by_cases hK : (G.kruskalForest lt).Adj a b
  · exact hK.reachable
  · exact ((reachable_kruskalForest_deleteEdges_iff _).mpr
      (reachable_deleteEdges_of_not_kruskalForest_adj hab hK)).mono (deleteEdges_le _)

/-- **Kruskal's forest is a spanning forest.** For a well-order `lt` on `Sym2 V`, for instance a
strict total order on a finite type, `G.kruskalForest lt` is a spanning forest of `G`. -/
theorem isSpanningForest_kruskalForest [IsWellOrder (Sym2 V) lt] :
    (G.kruskalForest lt).IsSpanningForest G :=
  ⟨kruskalForest_le G lt, isAcyclic_kruskalForest,
    funext₂ fun _ _ ↦ propext reachable_kruskalForest_iff⟩

/-- For a well-order `lt`, every edge of the path of `G.kruskalForest lt` between the ends of an
edge `uv` of `G` outside the forest precedes `uv`. -/
theorem lt_of_mem_edges_kruskalForest [IsWellOrder (Sym2 V) lt] (huv : G.Adj u v)
    (hK : ¬(G.kruskalForest lt).Adj u v) {p : (G.kruskalForest lt).Walk u v} (hp : p.IsPath)
    {f : Sym2 V} (hf : f ∈ p.edges) : lt f s(u, v) := by
  by_contra hlt
  refine (hp.mem_edges_iff_not_reachable_deleteEdges isAcyclic_kruskalForest).mp hf ?_
  refine ((reachable_kruskalForest_deleteEdges_iff _).mpr
    (reachable_deleteEdges_of_not_kruskalForest_adj huv hK)).mono (deleteEdges_anti ?_)
  simpa using hlt

/-- **Uniqueness of Kruskal's forest.** For a well-order `lt`, `G.kruskalForest lt` is the only
spanning forest `F` of `G` in which every edge of the forest path between the ends of an edge
`uv` of `G` outside `F` precedes `uv`. -/
theorem IsSpanningForest.eq_kruskalForest_iff [IsWellOrder (Sym2 V) lt] {F : SimpleGraph V}
    (hF : F.IsSpanningForest G) :
    F = G.kruskalForest lt ↔
      ∀ ⦃u v⦄, G.Adj u v → ¬F.Adj u v → ∀ (p : F.Walk u v), p.IsPath →
        ∀ f ∈ p.edges, lt f s(u, v) := by
  refine ⟨?_, fun h ↦ isSpanningForest_kruskalForest.eq_of_le hF fun u v huv ↦ ?_⟩
  · rintro rfl u v huv hK p hp f hf
    exact lt_of_mem_edges_kruskalForest huv hK hp hf
  -- An edge `uv` of `F` is selected: if its ends were joined by edges of `G` before `uv`, they
  -- would be joined by edges of `F` before `uv`, and `uv` would not be a bridge of `F`.
  refine kruskalForest_adj.mpr ⟨hF.le huv, fun hreach ↦ ?_⟩
  refine isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hF.isAcyclic huv) ?_
  have hlift : (F.deleteEdges {e | ¬lt e s(u, v)}).Reachable u v := by
    refine reachable_of_forall_adj_reachable (fun a b hab ↦ ?_) hreach
    obtain ⟨hab, hlt⟩ := deleteEdges_adj.mp hab
    simp only [Set.mem_ofPred_eq, not_not] at hlt
    by_cases hFab : F.Adj a b
    · exact (deleteEdges_adj.mpr ⟨hFab, by simpa using hlt⟩).reachable
    · obtain ⟨p, hp, -⟩ := hF.existsUnique_path hab.reachable
      refine ⟨p.toDeleteEdges _ fun f hf hf' ↦ hf' ?_⟩
      exact _root_.trans (h hab hFab p hp f hf) hlt
  exact hlift.mono (deleteEdges_anti (Set.singleton_subset_iff.mpr (irrefl _)))

end Order

section Weight

variable [Finite V] {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
  {w : Sym2 V → R} {G : SimpleGraph V} {lt : Sym2 V → Sym2 V → Prop}

/-- **Kruskal's theorem.** On a finite vertex type, if `lt` is a strict total order on `Sym2 V`
in which every edge of `G` precedes the edges of `G` of greater weight, then
`G.kruskalForest lt` is a minimum spanning forest of `G`. -/
theorem isMinSpanningForest_kruskalForest [IsStrictTotalOrder (Sym2 V) lt]
    (hw : ∀ ⦃e e'⦄, e ∈ G.edgeSet → e' ∈ G.edgeSet → w e < w e' → lt e e') :
    IsMinSpanningForest w (G.kruskalForest lt) G := by
  have := Finite.isWellOrder lt
  have hK := isSpanningForest_kruskalForest (G := G) (lt := lt)
  refine hK.isMinSpanningForest_of_cycle fun u v huv p hp f hf ↦ ?_
  by_cases hadj : (G.kruskalForest lt).Adj u v
  · -- The forest path of a forest edge `uv` is `uv` itself.
    suffices f = s(u, v) from this ▸ le_rfl
    by_contra hne
    exact (hp.mem_edges_iff_not_reachable_deleteEdges hK.isAcyclic).mp hf
      (deleteEdges_adj.mpr ⟨hadj, Ne.symm hne⟩).reachable
  · have hlt := lt_of_mem_edges_kruskalForest huv hadj hp hf
    exact not_lt.mp fun h ↦ asymm hlt
      (hw huv (edgeSet_mono hK.le (p.edges_subset_edgeSet hf)) h)

end Weight

end SimpleGraph
