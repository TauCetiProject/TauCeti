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
# Minimum spanning forests, the cut property and the cycle property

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

Both rest on exchanging one edge of a minimum spanning forest for another
(`SimpleGraph.IsSpanningForest.exists_cut_exchange`,
`SimpleGraph.IsSpanningForest.exists_cycle_exchange`) and on the change of weight under such an
exchange. Strict monotonicity of addition cannot be dropped from the statements about every minimum
spanning forest: with weights in `WithTop ℕ`, take a triangle with weights `1, 2, 3` and a pendant
edge of weight `⊤`. Every spanning tree has weight `⊤`, so all three are minimum, and the one
through the edges of weights `2` and `3` omits the strictly lightest edge leaving one of its ends.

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
* `SimpleGraph.Connected.isMinSpanningForest_iff`: the minimum spanning forests of a connected
  graph are its spanning trees of least weight.
* `SimpleGraph.IsMinSpanningForest.exists_of_cut_of_subset_of_disjoint`,
  `SimpleGraph.IsMinSpanningForest.exists_of_cycle_of_subset_of_disjoint`: constrained cut and
  cycle properties retaining prescribed edges and avoiding forbidden edges.
* `SimpleGraph.exists_isMinSpanningForest_adj_of_cut`, `SimpleGraph.IsMinSpanningForest.adj_of_cut`:
  the cut property.
* `SimpleGraph.exists_isMinSpanningForest_notMem_of_cycle`,
  `SimpleGraph.IsMinSpanningForest.notMem_of_cycle`: the cycle property.

## References

* Jeff Erickson, *Algorithms*, first edition, 2019, Chapter 7, Lemma 7.2, for the cut property on
  connected graphs with distinct real weights.
* Robert E. Tarjan, *Data Structures and Network Algorithms*, SIAM, 1983, Chapter 6, for the cut
  and cycle properties as the blue and red rules.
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

/-- The minimum spanning forests of a connected graph `G` are its spanning trees whose weight is at
most the weight of every spanning tree of `G`. -/
theorem Connected.isMinSpanningForest_iff [AddCommMonoid R] [LE R] {w : Sym2 V → R}
    (hG : G.Connected) :
    IsMinSpanningForest w F G ↔ (F ≤ G ∧ F.IsTree) ∧
      ∀ T : SimpleGraph V, T ≤ G → T.IsTree → totalWeight w F ≤ totalWeight w T := by
  rw [← hG.isSpanningForest_iff_le_and_isTree]
  exact ⟨fun h ↦ ⟨h.isSpanningForest, fun T hT hT' ↦
      h.totalWeight_le (hG.isSpanningForest_iff_le_and_isTree.mpr ⟨hT, hT'⟩)⟩,
    fun h ↦ ⟨h.1, fun T hT ↦ h.2 T hT.le (hT.isTree hG)⟩⟩

/-! ### The cut property and the cycle property -/

section Exchange

variable [Finite V] [AddCommMonoid R]

section Constrained

variable [Preorder R] [AddLeftMono R]

/-- **The constrained cut property.** A lightest edge leaving a cut among the edges outside
`D` can be added to a minimum spanning forest while retaining every edge in `B` and avoiding
`D`, provided no edge of `B` leaves the cut. -/
theorem IsMinSpanningForest.exists_of_cut_of_subset_of_disjoint
    {w : Sym2 V → R} {B D : Set (Sym2 V)} (hF : IsMinSpanningForest w F G)
    (hB : B ⊆ F.edgeSet) (hD : Disjoint F.edgeSet D) {S : Set V} {u v : V}
    (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S) (hnD : s(u, v) ∉ D)
    (hclosed : ∀ ⦃x y : V⦄, s(x, y) ∈ B → x ∈ S → y ∈ S)
    (hmin : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → s(x, y) ∉ D →
      w s(u, v) ≤ w s(x, y)) :
    ∃ F', IsMinSpanningForest w F' G ∧ insert s(u, v) B ⊆ F'.edgeSet ∧
      Disjoint F'.edgeSet D := by
  by_cases hFuv : F.Adj u v
  · exact ⟨F, hF, Set.insert_subset_iff.mpr ⟨(mem_edgeSet _).mpr hFuv, hB⟩, hD⟩
  obtain ⟨x, y, hxy, hx, hy, hF'⟩ := hF.isSpanningForest.exists_cut_exchange huv hu hv
  have hxyF : s(x, y) ∈ F.edgeSet := (mem_edgeSet _).mpr hxy
  have hxyD : s(x, y) ∉ D := Set.disjoint_left.mp hD hxyF
  have hxyB : s(x, y) ∉ B := fun he ↦ hy (hclosed he hx)
  have hweight := totalWeight_deleteEdges_sup_edge_le hxyF huv.ne
    (fun h ↦ hFuv (deleteEdges_le _ h)) (hmin (hF.isSpanningForest.le hxy) hx hy hxyD)
  refine ⟨_, hF.of_totalWeight_le hF' hweight, ?_, ?_⟩
  · rw [edgeSet_deleteEdges_sup_edge huv.ne]
    intro e he
    rcases he with rfl | he
    · exact .inr rfl
    · exact .inl ⟨hB he, fun h ↦ hxyB (h ▸ he)⟩
  · rw [edgeSet_deleteEdges_sup_edge huv.ne]
    exact Set.disjoint_union_left.mpr
      ⟨hD.mono_left Set.sdiff_subset, Set.disjoint_singleton_left.mpr hnD⟩

/-- **The constrained cycle property.** A heaviest edge outside `B` on a cycle avoiding `D`
can be excluded from a minimum spanning forest while retaining every edge in `B` and avoiding
`D`. -/
theorem IsMinSpanningForest.exists_of_cycle_of_subset_of_disjoint
    {w : Sym2 V → R} {B D : Set (Sym2 V)} (hF : IsMinSpanningForest w F G)
    (hB : B ⊆ F.edgeSet) (hD : Disjoint F.edgeSet D) {a : V} {c : G.Walk a a}
    (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges) (hnB : e ∉ B)
    (hnoRed : ∀ e' ∈ c.edges, e' ∉ D)
    (hmax : ∀ e' ∈ c.edges, e' ∉ B → w e' ≤ w e) :
    ∃ F', IsMinSpanningForest w F' G ∧ B ⊆ F'.edgeSet ∧
      Disjoint F'.edgeSet (insert e D) := by
  by_cases heF : e ∈ F.edgeSet
  · obtain ⟨x, y, hxyc, hxy, hF'⟩ := hF.isSpanningForest.exists_cycle_exchange hc he heF
    have hxyF : s(x, y) ∉ F.edgeSet := (mem_edgeSet _).not.mpr hxy
    have hxyB : s(x, y) ∉ B := fun h ↦ hxyF (hB h)
    have hne : s(x, y) ≠ e := fun h ↦ hxyF (h ▸ heF)
    have hweight := totalWeight_deleteEdges_sup_edge_le heF (c.adj_of_mem_edges hxyc).ne
      (fun h ↦ hxy (deleteEdges_le _ h)) (hmax _ hxyc hxyB)
    refine ⟨_, hF.of_totalWeight_le hF' hweight, ?_, ?_⟩
    · rw [edgeSet_deleteEdges_sup_edge (c.adj_of_mem_edges hxyc).ne]
      exact fun f hf ↦ .inl ⟨hB hf, fun h ↦ hnB (h ▸ hf)⟩
    · rw [edgeSet_deleteEdges_sup_edge (c.adj_of_mem_edges hxyc).ne]
      refine Set.disjoint_left.mpr ?_
      intro f hf hred
      rcases hf with ⟨hf, hfe⟩ | rfl
      · rcases hred with rfl | hred
        · exact hfe rfl
        · exact Set.disjoint_left.mp hD hf hred
      · rcases hred with heq | hred
        · exact hne heq
        · exact hnoRed _ hxyc hred
  · exact ⟨F, hF, hB, Set.disjoint_insert_right.mpr ⟨heF, hD⟩⟩

end Constrained

variable [LinearOrder R]

/-- **The cut property.** If `uv` is an edge of `G` of least weight among the edges of `G` leaving
a set `S` of vertices, some minimum spanning forest of `G` contains `uv`. -/
theorem exists_isMinSpanningForest_adj_of_cut [IsOrderedAddMonoid R] (w : Sym2 V → R)
    {S : Set V} (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S)
    (hmin : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → w s(u, v) ≤ w s(x, y)) :
    ∃ F, IsMinSpanningForest w F G ∧ F.Adj u v := by
  obtain ⟨T, hT⟩ := exists_isMinSpanningForest w G
  obtain ⟨F, hF, hB, -⟩ := hT.exists_of_cut_of_subset_of_disjoint
    (B := ∅) (D := ∅) (Set.empty_subset _) (Set.disjoint_empty _) huv hu hv
    (Set.notMem_empty _) (fun _ _ h ↦ h.elim) (fun _ _ hxy hx hy _ ↦ hmin hxy hx hy)
  exact ⟨F, hF, (mem_edgeSet _).mp (hB (Set.mem_insert _ _))⟩

/-- **The cycle property.** If `e` is an edge of greatest weight on a cycle `c` of `G`, some
minimum spanning forest of `G` does not contain `e`. -/
theorem exists_isMinSpanningForest_notMem_of_cycle [IsOrderedAddMonoid R] (w : Sym2 V → R)
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges)
    (hmax : ∀ e' ∈ c.edges, w e' ≤ w e) :
    ∃ F, IsMinSpanningForest w F G ∧ e ∉ F.edgeSet := by
  obtain ⟨T, hT⟩ := exists_isMinSpanningForest w G
  obtain ⟨F, hF, -, hD⟩ := hT.exists_of_cycle_of_subset_of_disjoint
    (B := ∅) (D := ∅) (Set.empty_subset _) (Set.disjoint_empty _) hc he
    (Set.notMem_empty _) (fun _ _ ↦ Set.notMem_empty _) (fun e' he' _ ↦ hmax e' he')
  exact ⟨F, hF, (Set.disjoint_insert_right.mp hD).1⟩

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

end SimpleGraph
