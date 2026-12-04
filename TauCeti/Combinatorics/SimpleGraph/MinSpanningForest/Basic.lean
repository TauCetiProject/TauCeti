/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Set.Finite.Lemmas
public import TauCeti.Combinatorics.SimpleGraph.SpanningForest

/-!
# Minimum spanning forests: cut and cycle properties, optimality criteria

Let `w : Sym2 V → R` be a weight on unordered pairs of vertices, with values in an ordered
commutative monoid. The weight of a graph `F` is the sum of `w` over the edges of `F`
(`SimpleGraph.totalWeight`), and a minimum spanning forest of `G` is a spanning forest of `G` of
least weight among all spanning forests of `G` (`SimpleGraph.IsMinSpanningForest`). Only the values
of `w` on edges of the graphs in question matter. Disconnected graphs are not excluded: on a
connected graph the minimum spanning forests are the spanning trees of least weight.

Every graph on a finite vertex type has a minimum spanning forest. The two classical criteria for
an edge to belong to one are proved here.

* *The cut property.* An edge of least weight among the edges of `G` leaving a set `S` of vertices
  lies in some minimum spanning forest; if it is strictly lighter than every other edge leaving
  `S` and addition of weights is strictly monotone, it lies in every minimum spanning forest.
* *The cycle property.* An edge of greatest weight on a cycle of `G` is missing from some minimum
  spanning forest; if it is strictly heavier than every other edge of the cycle and addition of
  weights is strictly monotone, it is missing from every minimum spanning forest.

Two criteria decide whether a given spanning forest `F` of `G` is of minimum weight.

* *The cycle criterion.* Every edge `uv` of `G` weighs at least as much as each edge of the forest
  path from `u` to `v`.
* *The cut criterion.* Every edge `f` of `F` weighs at most as much as each edge of `G` whose ends
  are not joined in `F - f`.

The two criteria are equivalent for every spanning forest, and each implies that `F` is a minimum
spanning forest. Conversely a minimum spanning forest satisfies both when the weights are linearly
ordered and addition of weights is strictly monotone, so that for weights in a linearly ordered
cancellative commutative monoid each criterion characterizes the minimum spanning forests.

The cut and cycle properties rest on exchanging one edge of a minimum spanning forest for another
(`SimpleGraph.IsSpanningForest.exists_cut_exchange`,
`SimpleGraph.IsSpanningForest.exists_cycle_exchange`) and on the change of weight under such an
exchange. The optimality criteria rest instead on the exchange criterion for an edge on a forest
path (`SimpleGraph.isSpanningForest_exchange_iff`) and, for sufficiency, on the symmetric exchange
between two spanning forests (`SimpleGraph.IsSpanningForest.exists_symm_exchange`).

Strict monotonicity of addition cannot be dropped from the statements about every minimum spanning
forest: with weights in `WithTop ℕ`, take a triangle with weights `1, 2, 3` and a pendant edge of
weight `⊤`. Every spanning tree has weight `⊤`, so all three are minimum, and the one through the
edges of weights `2` and `3` omits the strictly lightest edge leaving one of its ends. The same tree
fails the cycle criterion: the omitted edge of weight `1` is lighter than both edges of its forest
path.

## Main definitions

* `SimpleGraph.totalWeight w F`: the sum of `w` over the edges of `F`.
* `SimpleGraph.IsMinSpanningForest w F G`: `F` is a spanning forest of `G` of least weight.

## Main results

* `SimpleGraph.totalWeight_deleteEdges_add`, `SimpleGraph.totalWeight_sup_edge`: the weight after
  deleting or adding a single edge.
* `SimpleGraph.totalWeight_deleteEdges_sup_edge_le`,
  `SimpleGraph.totalWeight_deleteEdges_sup_edge_lt`,
  `SimpleGraph.le_of_totalWeight_le_deleteEdges_sup_edge`: comparing the weights before and after
  an edge exchange in a finite-edge graph.
* `SimpleGraph.exists_isMinSpanningForest`: every graph on a finite vertex type has a minimum
  spanning forest.
* `SimpleGraph.exists_isMinSpanningForest_adj_of_cut`, `SimpleGraph.IsMinSpanningForest.adj_of_cut`:
  the cut property.
* `SimpleGraph.exists_isMinSpanningForest_notMem_of_cycle`,
  `SimpleGraph.IsMinSpanningForest.notMem_of_cycle`: the cycle property.
* `SimpleGraph.IsSpanningForest.forall_mem_edges_le_iff_forall_not_reachable_le`: the cycle and cut
  criteria are equivalent.
* `SimpleGraph.IsSpanningForest.isMinSpanningForest_of_cycle`,
  `SimpleGraph.IsSpanningForest.isMinSpanningForest_of_cut`: either criterion makes a spanning
  forest a minimum spanning forest.
* `SimpleGraph.IsMinSpanningForest.le_of_mem_edges`,
  `SimpleGraph.IsMinSpanningForest.le_of_not_reachable`: a minimum spanning forest satisfies the
  cycle and cut criteria, when the weights are linearly ordered and addition is strictly monotone.
* `SimpleGraph.isMinSpanningForest_iff_cycle`, `SimpleGraph.isMinSpanningForest_iff_cut`: the
  optimality criteria, for weights in a linearly ordered cancellative commutative monoid.

## References

* Jeff Erickson, *Algorithms*, first edition, 2019, Chapter 7, Lemma 7.2, for the cut property on
  connected graphs with distinct real weights.
* Robert E. Tarjan, *Data Structures and Network Algorithms*, SIAM, 1983, Chapter 6, for the cut
  and cycle properties as the blue and red rules.
* Bernhard Korte and Jens Vygen, *Combinatorial Optimization*, sixth edition, Springer, 2018,
  Theorem 6.3, for the optimality criteria on connected graphs with real weights.
-/

public section

namespace SimpleGraph

variable {V R : Type*} {F F' G H : SimpleGraph V} {u v : V}

section Weight

variable [AddCommMonoid R] (w : Sym2 V → R)

/-- The weight of a graph `F` for an edge weight `w`: the sum of `w` over the edges of `F`. The sum
is a `finsum`, so it says something only when `F` has finitely many edges, for instance when the
vertex type is finite. -/
noncomputable def totalWeight (F : SimpleGraph V) : R :=
  ∑ᶠ e ∈ F.edgeSet, w e

theorem totalWeight_def (F : SimpleGraph V) : totalWeight w F = ∑ᶠ e ∈ F.edgeSet, w e := (rfl)

/-- The weight of a graph with finitely many edges is the sum of the weights of its edges. -/
theorem totalWeight_eq_sum_edgeFinset (F : SimpleGraph V) [Fintype F.edgeSet] :
    totalWeight w F = ∑ e ∈ F.edgeFinset, w e :=
  finsum_mem_eq_toFinset_sum w F.edgeSet

/-- The graph without edges has weight `0`. -/
@[simp]
theorem totalWeight_bot : totalWeight w (⊥ : SimpleGraph V) = 0 := by
  simp [totalWeight_def]

/-- Deleting an edge `f` from a finite-edge graph `F` reduces its weight by `w f`. -/
theorem totalWeight_deleteEdges_add [Finite F.edgeSet] {f : Sym2 V} (hf : f ∈ F.edgeSet) :
    totalWeight w (F.deleteEdges {f}) + w f = totalWeight w F := by
  rw [totalWeight_def, totalWeight_def, edgeSet_deleteEdges, add_comm,
    ← finsum_mem_insert w (s := F.edgeSet \ {f}) (fun h ↦ h.2 rfl)
      ((Set.toFinite F.edgeSet).subset Set.sdiff_subset),
    Set.insert_sdiff_singleton, Set.insert_eq_of_mem hf]

/-- Adding a new edge `uv` to a finite-edge graph `H` adds `w s(u, v)` to its weight. -/
theorem totalWeight_sup_edge [Finite H.edgeSet] (huv : u ≠ v) (h : ¬H.Adj u v) :
    totalWeight w (H ⊔ edge u v) = totalWeight w H + w s(u, v) := by
  rw [totalWeight_def, totalWeight_def, edgeSet_sup, edgeSet_edge_of_ne huv, Set.union_singleton,
    finsum_mem_insert w ((mem_edgeSet H).not.mpr h) (Set.toFinite _), add_comm]

variable {w}

local instance [Finite F.edgeSet] (s : Set (Sym2 V)) : Finite (F.deleteEdges s).edgeSet :=
  (Set.toFinite F.edgeSet).subset (edgeSet_mono (deleteEdges_le _))

/-- Exchanging an edge `f` of `F` for an edge `uv` of weight at most `w f` does not raise the weight
of `F`. -/
theorem totalWeight_deleteEdges_sup_edge_le [Finite F.edgeSet] [LE R] [AddLeftMono R]
    {f : Sym2 V}
    (hf : f ∈ F.edgeSet) (huv : u ≠ v) (h : ¬(F.deleteEdges {f}).Adj u v)
    (hw : w s(u, v) ≤ w f) : totalWeight w (F.deleteEdges {f} ⊔ edge u v) ≤ totalWeight w F := by
  rw [totalWeight_sup_edge w huv h, ← totalWeight_deleteEdges_add w hf]
  exact add_le_add_right hw _

/-- Exchanging an edge `f` of `F` for an edge `uv` of weight less than `w f` lowers the weight of
`F`, when addition is strictly monotone. -/
theorem totalWeight_deleteEdges_sup_edge_lt [Finite F.edgeSet] [LT R] [AddLeftStrictMono R]
    {f : Sym2 V}
    (hf : f ∈ F.edgeSet) (huv : u ≠ v) (h : ¬(F.deleteEdges {f}).Adj u v)
    (hw : w s(u, v) < w f) : totalWeight w (F.deleteEdges {f} ⊔ edge u v) < totalWeight w F := by
  rw [totalWeight_sup_edge w huv h, ← totalWeight_deleteEdges_add w hf]
  exact add_lt_add_right hw _

/-- If addition reflects order and an edge exchange in a finite-edge graph does not lower its
total weight, the inserted edge weighs at least as much as the deleted edge. -/
theorem le_of_totalWeight_le_deleteEdges_sup_edge [Finite F.edgeSet] [LE R] [AddLeftReflectLE R]
    {f : Sym2 V} (hf : f ∈ F.edgeSet) (huv : u ≠ v) (h : ¬(F.deleteEdges {f}).Adj u v)
    (hw : totalWeight w F ≤ totalWeight w (F.deleteEdges {f} ⊔ edge u v)) :
    w f ≤ w s(u, v) := by
  rw [totalWeight_sup_edge w huv h, ← totalWeight_deleteEdges_add w hf] at hw
  exact le_of_add_le_add_left hw

end Weight

/-- A minimum spanning forest of `G` for the edge weight `w`: a spanning forest of `G` whose weight
is at most the weight of every spanning forest of `G`. On a connected graph these are the spanning
trees of least weight. -/
structure IsMinSpanningForest [AddCommMonoid R] [LE R] (w : Sym2 V → R) (F G : SimpleGraph V) :
    Prop where
  /-- A minimum spanning forest is a spanning forest. -/
  isSpanningForest : F.IsSpanningForest G
  /-- A minimum spanning forest weighs at most as much as every spanning forest. -/
  totalWeight_le ⦃F' : SimpleGraph V⦄ : F'.IsSpanningForest G → totalWeight w F ≤ totalWeight w F'

namespace IsMinSpanningForest

variable [AddCommMonoid R] {w : Sym2 V → R}

/-- Two minimum spanning forests of `G` have the same weight. -/
theorem totalWeight_eq [PartialOrder R] (hF : IsMinSpanningForest w F G)
    (hF' : IsMinSpanningForest w F' G) : totalWeight w F = totalWeight w F' :=
  (hF.totalWeight_le hF'.isSpanningForest).antisymm (hF'.totalWeight_le hF.isSpanningForest)

/-- A spanning forest of `G` weighing at most as much as a minimum spanning forest of `G` is a
minimum spanning forest of `G`. -/
theorem of_totalWeight_le [Preorder R] (hF : IsMinSpanningForest w F G)
    (hF' : F'.IsSpanningForest G) (h : totalWeight w F' ≤ totalWeight w F) :
    IsMinSpanningForest w F' G :=
  ⟨hF', fun _ hF'' ↦ h.trans (hF.totalWeight_le hF'')⟩

end IsMinSpanningForest

/-- Every graph on a finite vertex type has a minimum spanning forest, for weights in a linearly
ordered commutative monoid. -/
theorem exists_isMinSpanningForest [Finite V] [AddCommMonoid R] [LinearOrder R]
    (w : Sym2 V → R) (G : SimpleGraph V) : ∃ F, IsMinSpanningForest w F G := by
  obtain ⟨F, hF, hmin⟩ := Set.exists_min_image {F : SimpleGraph V | F.IsSpanningForest G}
    (totalWeight w) (Set.toFinite _) G.exists_isSpanningForest
  exact ⟨F, hF, fun F' hF' ↦ hmin F' hF'⟩

/-! ### The cut property and the cycle property -/

section Exchange

variable [Finite V] [AddCommMonoid R] [LinearOrder R]

/-- **The cut property.** If `uv` is an edge of `G` of least weight among the edges of `G` leaving
a set `S` of vertices, some minimum spanning forest of `G` contains `uv`. -/
theorem exists_isMinSpanningForest_adj_of_cut [IsOrderedAddMonoid R] (w : Sym2 V → R)
    {S : Set V} (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S)
    (hmin : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → w s(u, v) ≤ w s(x, y)) :
    ∃ F, IsMinSpanningForest w F G ∧ F.Adj u v := by
  obtain ⟨T, hT⟩ := exists_isMinSpanningForest w G
  by_cases hTuv : T.Adj u v
  · exact ⟨T, hT, hTuv⟩
  -- Exchange an edge `xy` of `T` leaving `S` for `uv`; the weight does not go up.
  obtain ⟨x, y, hxy, hx, hy, hT'⟩ := hT.isSpanningForest.exists_cut_exchange huv hu hv
  exact ⟨_, hT.of_totalWeight_le hT' (totalWeight_deleteEdges_sup_edge_le
    ((mem_edgeSet _).mpr hxy) huv.ne (fun h ↦ hTuv (deleteEdges_le _ h))
    (hmin (hT.isSpanningForest.le hxy) hx hy)), .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, huv.ne⟩)⟩

/-- **The cycle property.** If `e` is an edge of greatest weight on a cycle `c` of `G`, some
minimum spanning forest of `G` does not contain `e`. -/
theorem exists_isMinSpanningForest_notMem_of_cycle [IsOrderedAddMonoid R] (w : Sym2 V → R)
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges)
    (hmax : ∀ e' ∈ c.edges, w e' ≤ w e) :
    ∃ F, IsMinSpanningForest w F G ∧ e ∉ F.edgeSet := by
  obtain ⟨T, hT⟩ := exists_isMinSpanningForest w G
  by_cases heT : e ∉ T.edgeSet
  · exact ⟨T, hT, heT⟩
  rw [not_not] at heT
  -- Exchange `e` for an edge `xy` of `c` outside `T`; the weight does not go up.
  obtain ⟨x, y, hxyc, hxy, hT'⟩ := hT.isSpanningForest.exists_cycle_exchange hc he heT
  refine ⟨_, hT.of_totalWeight_le hT' (totalWeight_deleteEdges_sup_edge_le heT
    (c.adj_of_mem_edges hxyc).ne (fun h ↦ hxy (deleteEdges_le _ h)) (hmax _ hxyc)), ?_⟩
  · -- `e` is deleted, and it is not `xy`, which is not an edge of `T`.
    rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_edge_of_ne (c.adj_of_mem_edges hxyc).ne]
    rintro (⟨-, h⟩ | rfl)
    · exact h rfl
    · exact hxy heT

end Exchange

section StrictMono

variable [Finite V] [AddCommMonoid R] [Preorder R] [AddLeftStrictMono R] {w : Sym2 V → R}

/-- **The cut property, strict form.** If `uv` is an edge of `G` leaving a set `S` of vertices and
strictly lighter than every other edge of `G` leaving `S`, every minimum spanning forest of `G`
contains `uv`. -/
theorem IsMinSpanningForest.adj_of_cut (hF : IsMinSpanningForest w F G) {S : Set V}
    (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S)
    (hlt : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → s(x, y) ≠ s(u, v) → w s(u, v) < w s(x, y)) :
    F.Adj u v := by
  by_contra hFuv
  -- Exchanging an edge `xy` of `F` leaving `S` for `uv` would give a lighter spanning forest.
  obtain ⟨x, y, hxy, hx, hy, hF'⟩ := hF.isSpanningForest.exists_cut_exchange huv hu hv
  have hne : s(x, y) ≠ s(u, v) := fun h ↦ hFuv ((mem_edgeSet _).mp (h ▸ (mem_edgeSet _).mpr hxy))
  exact (hF.totalWeight_le hF').not_gt (totalWeight_deleteEdges_sup_edge_lt
    ((mem_edgeSet _).mpr hxy) huv.ne (fun h ↦ hFuv (deleteEdges_le _ h))
    (hlt (hF.isSpanningForest.le hxy) hx hy hne))

/-- **The cycle property, strict form.** If `e` is an edge of a cycle `c` of `G` strictly heavier
than every other edge of `c`, no minimum spanning forest of `G` contains `e`. -/
theorem IsMinSpanningForest.notMem_of_cycle (hF : IsMinSpanningForest w F G) {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges)
    (hlt : ∀ e' ∈ c.edges, e' ≠ e → w e' < w e) : e ∉ F.edgeSet := by
  intro heF
  -- Exchanging `e` for an edge `xy` of `c` outside `F` would give a lighter spanning forest.
  obtain ⟨x, y, hxyc, hxy, hF'⟩ := hF.isSpanningForest.exists_cycle_exchange hc he heF
  have hne : s(x, y) ≠ e := fun h ↦ hxy ((mem_edgeSet _).mp (h ▸ heF))
  exact (hF.totalWeight_le hF').not_gt (totalWeight_deleteEdges_sup_edge_lt heF
    (c.adj_of_mem_edges hxyc).ne (fun h ↦ hxy (deleteEdges_le _ h)) (hlt _ hxyc hne))

end StrictMono

/-! ### Optimality criteria -/

/-- **The cycle and cut conditions agree.** Let `F` be a spanning forest of `G`. Every edge `uv`
of `G` weighs at least as much as each edge of the forest path from `u` to `v` exactly when every
edge `f` of `F` weighs at most as much as each edge of `G` whose ends are not joined in `F - f`.
No property of the weights is involved. -/
theorem IsSpanningForest.forall_mem_edges_le_iff_forall_not_reachable_le [LE R] {w : Sym2 V → R}
    (hF : F.IsSpanningForest G) :
    (∀ ⦃u v⦄, G.Adj u v → ∀ p : F.Walk u v, p.IsPath → ∀ f ∈ p.edges, w f ≤ w s(u, v)) ↔
      ∀ f ∈ F.edgeSet, ∀ ⦃u v⦄, G.Adj u v → ¬(F.deleteEdges {f}).Reachable u v →
        w f ≤ w s(u, v) := by
  -- An edge `f` of `F` lies on the forest path from `u` to `v` exactly when deleting it separates
  -- `u` from `v`.
  refine ⟨fun h f _ u v huv hnr ↦ ?_, fun h u v huv p hp f hfp ↦ ?_⟩
  · obtain ⟨p, hp, -⟩ := hF.existsUnique_path huv.reachable
    exact h huv p hp f ((hp.mem_edges_iff_not_reachable_deleteEdges hF.isAcyclic).mpr hnr)
  · exact h f (p.edges_subset_edgeSet hfp) huv
      ((hp.mem_edges_iff_not_reachable_deleteEdges hF.isAcyclic).mp hfp)

section Optimality

variable [Finite V] [AddCommMonoid R] {w : Sym2 V → R}

/-- **Sufficiency of the cycle condition.** A spanning forest `F` of `G` such that every edge `uv`
of `G` weighs at least as much as each edge of the forest path from `u` to `v` is a minimum spanning
forest of `G`. Cancellation of weights is not needed. -/
theorem IsSpanningForest.isMinSpanningForest_of_cycle [Preorder R] [AddLeftMono R]
    (hF : F.IsSpanningForest G)
    (h : ∀ ⦃u v⦄, G.Adj u v → ∀ p : F.Walk u v, p.IsPath → ∀ f ∈ p.edges, w f ≤ w s(u, v)) :
    IsMinSpanningForest w F G := by
  refine ⟨hF, fun F' hF' ↦ ?_⟩
  -- Induction on the number of edges of `F'` outside `F`.
  obtain ⟨n, hn⟩ : ∃ n, (F'.edgeSet \ F.edgeSet).ncard = n := ⟨_, rfl⟩
  induction n generalizing F' with
  | zero =>
    -- `F' ≤ F`, and a spanning forest is a maximal acyclic subgraph, so `F' = F`.
    rw [Set.ncard_eq_zero, Set.sdiff_eq_empty, edgeSet_subset_edgeSet] at hn
    rw [(isSpanningForest_iff_maximal.mp hF').eq_of_le ⟨hF.le, hF.isAcyclic⟩ hn]
  | succ n ih =>
    -- Exchange an edge `e = uv` of `F'` outside `F` for an edge `f = xy` of `F` outside `F'` such
    -- that `F - f + e` and `F' - e + f` are both spanning forests.
    obtain ⟨e, he, heF⟩ := Set.nonempty_of_ncard_ne_zero (s := F'.edgeSet \ F.edgeSet) (by omega)
    obtain ⟨f, hf, hfF', hFfe, hF'ef⟩ := hF.exists_symm_exchange hF' he heF
    induction e using Sym2.ind with | _ u v => ?_
    induction f using Sym2.ind with | _ x y => ?_
    rw [← edge] at hFfe hF'ef
    have hxy : x ≠ y := ((mem_edgeSet _).mp hf).ne
    -- By the exchange criterion `f` lies on the forest path of `e`, so `w f ≤ w e`.
    have huv : G.Adj u v := hF'.le ((mem_edgeSet _).mp he)
    obtain ⟨p, hp, -⟩ := hF.existsUnique_path huv.reachable
    have hw : w s(x, y) ≤ w s(u, v) :=
      h huv p hp _ ((isSpanningForest_exchange_iff hF huv hf hp).mp hFfe)
    -- `F' - e + f` weighs at most as much as `F'` and has one edge fewer outside `F`.
    refine (ih _ hF'ef ?_).trans (totalWeight_deleteEdges_sup_edge_le he hxy
      (fun h' ↦ hfF' ((mem_edgeSet _).mpr (deleteEdges_le _ h'))) hw)
    have hdiff : (F'.deleteEdges {s(u, v)} ⊔ edge x y).edgeSet \ F.edgeSet =
        (F'.edgeSet \ F.edgeSet) \ {s(u, v)} := by
      rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_edge_of_ne hxy]
      ext g
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      grind
    rw [hdiff, Set.ncard_sdiff_singleton_of_mem (s := F'.edgeSet \ F.edgeSet) ⟨he, heF⟩, hn,
      Nat.add_sub_cancel]

/-- **Sufficiency of the cut condition.** A spanning forest `F` of `G` such that every edge `f` of
`F` weighs at most as much as each edge of `G` whose ends are not joined in `F - f` is a minimum
spanning forest of `G`. Cancellation of weights is not needed. -/
theorem IsSpanningForest.isMinSpanningForest_of_cut [Preorder R] [AddLeftMono R]
    (hF : F.IsSpanningForest G)
    (h : ∀ f ∈ F.edgeSet, ∀ ⦃u v⦄, G.Adj u v → ¬(F.deleteEdges {f}).Reachable u v →
      w f ≤ w s(u, v)) :
    IsMinSpanningForest w F G :=
  hF.isMinSpanningForest_of_cycle (hF.forall_mem_edges_le_iff_forall_not_reachable_le.mpr h)

/-- In a minimum spanning forest `F` of `G`, every edge `uv` of `G` weighs at least as much as each
edge of the forest path from `u` to `v`, when the weights are linearly ordered and addition of
weights is strictly monotone. -/
theorem IsMinSpanningForest.le_of_mem_edges [LinearOrder R] [AddLeftStrictMono R]
    (hF : IsMinSpanningForest w F G) (huv : G.Adj u v) {p : F.Walk u v} (hp : p.IsPath)
    {f : Sym2 V} (hf : f ∈ p.edges) : w f ≤ w s(u, v) := by
  -- Otherwise exchanging `f` for the lighter edge `uv` would give a lighter spanning forest.
  by_contra hlt
  have hfF : f ∈ F.edgeSet := p.edges_subset_edgeSet hf
  have hnr := (hp.mem_edges_iff_not_reachable_deleteEdges hF.isSpanningForest.isAcyclic).mp hf
  exact (hF.totalWeight_le ((isSpanningForest_exchange_iff hF.isSpanningForest huv hfF hp).mpr
    hf)).not_gt (totalWeight_deleteEdges_sup_edge_lt hfF huv.ne (fun h ↦ hnr h.reachable)
    (not_le.mp hlt))

/-- In a minimum spanning forest `F` of `G`, every edge `f` of `F` weighs at most as much as each
edge of `G` whose ends are not joined in `F - f`, when the weights are linearly ordered and
addition of weights is strictly monotone. -/
theorem IsMinSpanningForest.le_of_not_reachable [LinearOrder R] [AddLeftStrictMono R]
    (hF : IsMinSpanningForest w F G) {f : Sym2 V} (hf : f ∈ F.edgeSet) (huv : G.Adj u v)
    (hnr : ¬(F.deleteEdges {f}).Reachable u v) : w f ≤ w s(u, v) :=
  hF.isSpanningForest.forall_mem_edges_le_iff_forall_not_reachable_le.mp
    (fun _ _ h _ hp _ hf ↦ hF.le_of_mem_edges h hp hf) f hf huv hnr

variable [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- **The cycle optimality criterion.** A spanning forest `F` of `G` is a minimum spanning forest
exactly when every edge `uv` of `G` weighs at least as much as each edge of the forest path from
`u` to `v`. -/
theorem isMinSpanningForest_iff_cycle (hF : F.IsSpanningForest G) :
    IsMinSpanningForest w F G ↔
      ∀ ⦃u v⦄, G.Adj u v → ∀ p : F.Walk u v, p.IsPath → ∀ f ∈ p.edges, w f ≤ w s(u, v) :=
  ⟨fun h _ _ huv _ hp _ hf ↦ h.le_of_mem_edges huv hp hf, hF.isMinSpanningForest_of_cycle⟩

/-- **The cut optimality criterion.** A spanning forest `F` of `G` is a minimum spanning forest
exactly when every edge `f` of `F` weighs at most as much as each edge of `G` whose ends are not
joined in `F - f`. -/
theorem isMinSpanningForest_iff_cut (hF : F.IsSpanningForest G) :
    IsMinSpanningForest w F G ↔
      ∀ f ∈ F.edgeSet, ∀ ⦃u v⦄, G.Adj u v → ¬(F.deleteEdges {f}).Reachable u v →
        w f ≤ w s(u, v) :=
  (isMinSpanningForest_iff_cycle hF).trans hF.forall_mem_edges_le_iff_forall_not_reachable_le

end Optimality

end SimpleGraph
