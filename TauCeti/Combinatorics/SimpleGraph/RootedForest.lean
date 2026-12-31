/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Preimage
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Spanning trees and rooted forests as edge sets

The matrix-tree theorems count spanning trees and rooted spanning forests of a finite simple graph
`G` by minors of its Laplacian. This file sets up the finite sets they count. An edge set
`F ⊆ G.edgeFinset` is read as the spanning subgraph `fromEdgeSet F`, on all vertices of `G`.

* `G.spanningTrees` is the set of edge sets `F ⊆ G.edgeFinset` for which `fromEdgeSet F` is a
  tree, and `G.numSpanningTrees` is their number.
* For a set `R` of vertices, `G.rootedForests R` is the set of edge sets `F ⊆ G.edgeFinset` for
  which `fromEdgeSet F` is acyclic and every vertex is joined in it to exactly one vertex of `R`:
  every component of the forest contains exactly one root.

The forests rooted at a single vertex are the spanning trees; on a nonempty vertex type no forest is
rooted at the empty set, and the only forest rooted at the whole vertex set is the empty one. The
forests rooted at all vertices but one are the single edges at that vertex. On `n` vertices a forest
rooted at `R` has `n - #R` edges, and conversely a set of `n - #R` edges in which every vertex is
joined to some vertex of `R` is a forest rooted at `R`. A graph has a spanning tree exactly when it
is connected, every spanning tree of a graph on `n` vertices has `n - 1` edges, a tree is its own
only spanning tree, and the number of spanning trees is invariant under isomorphism and monotone
under adding edges. Deleting an edge `s(a, z)` is a bijection from the spanning trees through it
onto the forests rooted at `{a, z}`, with inverse adding the edge; this is how spanning trees
through an edge are counted and weighted.

A forest rooted at two distinct vertices `a` and `z` has two trees, and every other vertex `x` lies
in exactly one of them. The forests rooted at `{a, z}` with `x` in the tree of `a` are those rooted
at `{x, z}` with `a` in the tree of `x`; this exchange of marked vertices is how the weights of the
two-component forests separating three vertices are compared.

Deleting an edge of a spanning tree leaves two components, those of its two ends. For a spanning
tree `T` and vertices `x ≠ v`, exactly one edge `s(w, v)` of `T` at `v` has `x` on the side of `w`:
the first edge of the path of `T` from `v` to `x`. Moving the root of `T` from `r` to `r'` along an
edge `s(r, r')` of `G` (`SimpleGraph.treeStep`) replaces the first edge of the path from `r'` to
`r` by `s(r, r')`, and gives again a spanning tree; this is the step of the rooted-tree chain of a
random walk.

Deleting a vertex of a spanning tree together with its edges leaves a forest rooted at the former
neighbours of that vertex, and every forest rooted at a set of neighbours of the vertex arises from
exactly one such tree. This is stated for graphs on `Option V`, with `none` the deleted vertex.

Deleting an edge of a spanning tree also keeps track of sides. The signed crossing
`pathCrossing T a z x y` of a pair `(x, y)` by the path from `a` to `z` in an edge set `T` is read
off from the two sides of `s(x, y)` in `T`: `1` if deleting `s(x, y)` leaves `a` with `x` and `y`
with `z`, `-1` if it leaves `a` with `y` and `x` with `z`. In a spanning tree it counts the steps
from `x` to `y` minus the steps from `y` to `x` of the path, and of any walk, from `a` to `z`. For
`a ≠ z`, a forest rooted at `{a, z}` that joins `x` to `a` and `y` to `z` is rooted at `{x, y}` as
well, so deleting `s(x, y)` matches the spanning trees crossed from `x` to `y` with these forests.
Summing, the weighted sum over the spanning trees of the crossings is `w s(x, y)` times the
difference between the weight of the forests rooted at `{a, z}` that join `x` to `a` and the weight
of those that join `y` to `a`; this is the combinatorial side of Kirchhoff's theorem that the unit
current from `a` to `z` is the expected crossing of the path of a weighted random spanning tree.

## Main definitions

* `SimpleGraph.spanningTrees`: the spanning trees of `G`, as edge sets.
* `SimpleGraph.numSpanningTrees`: the number of spanning trees of `G`.
* `SimpleGraph.forestWeight`: the weight of an edge set, the product of the weights of its edges.
* `SimpleGraph.rootedForests`: the spanning forests of `G` rooted at a set of vertices.
* `SimpleGraph.treeStep`: moving the root of a tree from `r` to `r'`.
* `SimpleGraph.pathCrossing`: the signed crossing of a pair of vertices by the path between two
  vertices in an edge set.

## Main results

* `SimpleGraph.rootedForests_singleton`: the forests rooted at a single vertex are the spanning
  trees.
* `SimpleGraph.isAcyclic_and_existsUnique_reachable_iff`: a finite graph is a forest in which every
  vertex is joined to exactly one vertex of `R` exactly when every vertex is joined to some vertex
  of `R` and it has `n - #R` edges.
* `SimpleGraph.card_add_card_of_mem_rootedForests`: a forest rooted at `R` on `n` vertices has
  `n - #R` edges.
* `SimpleGraph.mem_rootedForests_iff_card`: the forests rooted at `R` are the sets of `n - #R`
  edges in which every vertex is joined to some vertex of `R`.
* `SimpleGraph.rootedForests_univ_erase`: the forests rooted at all vertices but `x` are the single
  edges at `x`.
* `SimpleGraph.numSpanningTrees_pos_iff`, `SimpleGraph.spanningTrees_nonempty_iff`: a graph has a
  spanning tree if and only if it is connected.
* `SimpleGraph.card_add_one_of_mem_spanningTrees`: a spanning tree of a graph on `n` vertices has
  `n - 1` edges.
* `SimpleGraph.mem_rootedForests_pair_iff`: the forests rooted at two distinct vertices are the
  acyclic edge sets joining every vertex to exactly one of the two.
* `SimpleGraph.reachable_iff_not_reachable_of_mem_rootedForests_pair`: in a forest rooted at two
  distinct vertices, every vertex is joined to exactly one of them.
* `SimpleGraph.mem_rootedForests_pair_of_reachable_of_reachable`: for `a ≠ z`, a forest rooted at
  `{a, z}` is rooted at any pair `{x, y}` with `x` in the tree of `a` and `y` in that of `z`.
* `SimpleGraph.filter_rootedForests_pair_reachable_eq`: the forests rooted at `{a, z}` joining `x`
  to `a` are the forests rooted at `{x, z}` joining `a` to `x`.
* `SimpleGraph.sum_rootedForests_pair_eq_add`: the weight of the forests rooted at `{a, z}` split by
  the tree containing a third vertex.
* `SimpleGraph.erase_mem_rootedForests_pair`, `SimpleGraph.insert_mem_spanningTrees`: deleting
  an edge `s(a, z)` from a spanning tree gives a forest rooted at `{a, z}`, and adding it back gives
  a spanning tree.
* `SimpleGraph.sum_filter_spanningTrees_eq_mul_sum_filter_rootedForests`,
  `SimpleGraph.sum_filter_spanningTrees_eq_mul_sum_rootedForests`: the weight of the spanning trees
  through an edge `s(a, z)` is `w s(a, z)` times the weight of the forests rooted at `{a, z}`, also
  when both are restricted by a property of the forest left by deleting `s(a, z)`.
* `SimpleGraph.existsUnique_mk_mem_reachable_erase`: the first edge of the path of a spanning tree
  from `v` to `x ≠ v` is the only edge at `v` whose deletion leaves `x` on its far side.
* `SimpleGraph.treeStep_eq_insert_erase`, `SimpleGraph.treeStep_mem_spanningTrees`: moving the root
  of a spanning tree from `r` to `r'` replaces the first edge of the path from `r'` to `r` by
  `s(r, r')`, and gives a spanning tree when `s(r, r')` is an edge; it changes nothing when
  `s(r, r')` is already in the tree (`SimpleGraph.treeStep_of_mk_mem`).
* `SimpleGraph.bijOn_preimage_some_rootedForests`: deleting `none` is a bijection from the spanning
  trees of a graph on `Option V` in which the neighbours of `none` are the vertices of `R` onto the
  forests rooted at `R` of the induced graph on `V`;
  `SimpleGraph.bijOn_preimage_some_rootedForests_top` is the case of the complete graph.
* `SimpleGraph.numSpanningTrees_eq_sum_card_rootedForests`: the number of spanning trees of a graph
  on `Option V` as a sum of numbers of rooted forests over the sets of neighbours of `none`.
* `SimpleGraph.pathCrossing_eq_one_iff`, `SimpleGraph.pathCrossing_eq_neg_one_iff`,
  `SimpleGraph.pathCrossing_eq_zero_iff`: on a spanning tree through `s(x, y)`, the crossing is
  `1` or `-1` according to the sides of `a` and `z`, and on any spanning tree it is `0` exactly
  when deleting `s(x, y)` leaves `a` and `z` joined.
* `SimpleGraph.pathCrossing_add_pathCrossing`: on a spanning tree, signed crossings add up along
  the concatenation of paths.
* `SimpleGraph.pathCrossing_eq_count_sub_count`: on a spanning tree, the signed crossing of
  `(x, y)` is the number of steps from `x` to `y` minus the number of steps from `y` to `x` of any
  walk of the tree from `a` to `z`; by `SimpleGraph.Walk.IsPath.pathCrossing_eq_one_iff_mem`, it is
  `1` exactly when the path steps from `x` to `y`.
* `SimpleGraph.sum_forestWeight_mul_pathCrossing`: the weighted sum over the spanning trees of the
  signed crossings of an edge, as a difference of weights of forests rooted at `{a, z}`.
* `SimpleGraph.IsTree.numSpanningTrees_eq_one`: a tree has exactly one spanning tree.
* `SimpleGraph.Iso.numSpanningTrees_eq`, `SimpleGraph.numSpanningTrees_mono`: the number of
  spanning trees is an isomorphism invariant, and it does not decrease when edges are added.

## References

* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer, 2014, Chapter 4.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §4.4, the forward procedure (4.20), p. 117, and Exercise 4.23, for Kirchhoff's current theorem.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999, §5.3,
  equation (5.42), p. 25: there are as many rooted forests on `n` vertices as trees on `n + 1`
  vertices.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]

open Classical in
/-- The spanning trees of `G`, as edge sets: the sets `F` of edges of `G` for which the spanning
subgraph `fromEdgeSet F` is a tree. -/
noncomputable def spanningTrees : Finset (Finset (Sym2 V)) :=
  {F ∈ G.edgeFinset.powerset | (fromEdgeSet (F : Set (Sym2 V))).IsTree}

/-- The number of spanning trees of `G`. -/
noncomputable def numSpanningTrees : ℕ :=
  #G.spanningTrees

open Classical in
/-- The spanning forests of `G` rooted at a set `R` of vertices, as edge sets: the sets `F` of
edges of `G` for which the spanning subgraph `fromEdgeSet F` is acyclic and joins every vertex to
exactly one vertex of `R`. -/
noncomputable def rootedForests (R : Finset V) : Finset (Finset (Sym2 V)) :=
  {F ∈ G.edgeFinset.powerset | (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic ∧
    ∀ v, ∃! r, r ∈ R ∧ (fromEdgeSet (F : Set (Sym2 V))).Reachable v r}

variable {G}

/-- An edge set is a spanning tree of `G` when it consists of edges of `G` and spans a tree. -/
@[simp]
theorem mem_spanningTrees {F : Finset (Sym2 V)} :
    F ∈ G.spanningTrees ↔ F ⊆ G.edgeFinset ∧ (fromEdgeSet (F : Set (Sym2 V))).IsTree := by
  simp [spanningTrees]

/-- The number of spanning trees is the cardinality of `G.spanningTrees`. -/
theorem numSpanningTrees_def : G.numSpanningTrees = #G.spanningTrees :=
  (rfl)

/-- An edge set is a forest rooted at `R` when it consists of edges of `G`, spans an acyclic
graph, and joins every vertex to exactly one vertex of `R`. -/
@[simp]
theorem mem_rootedForests {R : Finset V} {F : Finset (Sym2 V)} :
    F ∈ G.rootedForests R ↔ F ⊆ G.edgeFinset ∧ (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic ∧
      ∀ v, ∃! r, r ∈ R ∧ (fromEdgeSet (F : Set (Sym2 V))).Reachable v r := by
  simp [rootedForests]

section ForestWeight

variable {M : Type*} [CommMonoid M]

/-- The weight `∏_{e ∈ F} w e` of an edge set `F`, for weights `w` on the unordered pairs of
vertices: the product of the weights of its edges. This is the weight of a spanning tree or of a
rooted spanning forest in the weighted matrix-tree theorems; for an electrical network, with the
conductances of the edges as weights, the weighted uniform spanning tree draws a spanning tree with
probability proportional to it. -/
def forestWeight (w : Sym2 V → M) (F : Finset (Sym2 V)) : M :=
  ∏ e ∈ F, w e

/-- The weight of an edge set is the product of the weights of its edges. -/
theorem forestWeight_def (w : Sym2 V → M) (F : Finset (Sym2 V)) :
    forestWeight w F = ∏ e ∈ F, w e :=
  (rfl)

/-- The empty edge set has weight `1`. -/
@[simp]
theorem forestWeight_empty (w : Sym2 V → M) : forestWeight w ∅ = 1 :=
  prod_empty

/-- With unit weights every edge set has weight `1`. -/
@[simp]
theorem forestWeight_one (F : Finset (Sym2 V)) : forestWeight (fun _ => (1 : M)) F = 1 :=
  prod_const_one

/-- A single edge has its own weight. -/
@[simp]
theorem forestWeight_singleton (w : Sym2 V → M) (e : Sym2 V) : forestWeight w {e} = w e :=
  prod_singleton w e

/-- Two distinct edges have the product of their weights as weight. -/
theorem forestWeight_pair [DecidableEq V] (w : Sym2 V → M) {e e' : Sym2 V} (h : e ≠ e') :
    forestWeight w {e, e'} = w e * w e' :=
  prod_pair h

/-- Adding a new edge multiplies the weight by the weight of that edge. -/
@[simp]
theorem forestWeight_insert [DecidableEq V] (w : Sym2 V → M) {e : Sym2 V} {F : Finset (Sym2 V)}
    (he : e ∉ F) : forestWeight w (insert e F) = w e * forestWeight w F :=
  prod_insert he

/-- The weight of an edge set is the weight of an edge `e ∈ F` times the weight of `F` with `e`
deleted. -/
theorem mul_forestWeight_erase [DecidableEq V] (w : Sym2 V → M) {e : Sym2 V}
    {F : Finset (Sym2 V)} (he : e ∈ F) : w e * forestWeight w (F.erase e) = forestWeight w F :=
  mul_prod_erase F w he

/-- The weight of an edge set only depends on the weights of its edges. -/
theorem forestWeight_congr {w w' : Sym2 V → M} {F : Finset (Sym2 V)}
    (h : ∀ e ∈ F, w e = w' e) : forestWeight w F = forestWeight w' F :=
  prod_congr rfl h

/-- An edge set whose edges all have weight `1` has weight `1`. -/
theorem forestWeight_eq_one {w : Sym2 V → M} {F : Finset (Sym2 V)} (h : ∀ e ∈ F, w e = 1) :
    forestWeight w F = 1 :=
  prod_eq_one h

/-- An edge set whose edges all have weight `b` has weight `b ^ #F`. -/
theorem forestWeight_eq_pow_card {w : Sym2 V → M} {F : Finset (Sym2 V)} {b : M}
    (h : ∀ e ∈ F, w e = b) : forestWeight w F = b ^ #F :=
  prod_eq_pow_card h

/-- The weight of the image of a set `s` under a map `g` that is injective on `s` is the product
over `s` of the weights of the edges `g x`. -/
theorem forestWeight_image [DecidableEq V] {α : Type*} (w : Sym2 V → M) {s : Finset α}
    {g : α → Sym2 V} (hg : Set.InjOn g s) : forestWeight w (s.image g) = ∏ x ∈ s, w (g x) :=
  prod_image hg

/-- If the weights of the edges of `F` lie in a submonoid `S`, so does the weight of `F`. -/
theorem forestWeight_mem {A : Type*} [SetLike A M] [SubmonoidClass A M] {S : A}
    {w : Sym2 V → M} {F : Finset (Sym2 V)} (h : ∀ e ∈ F, w e ∈ S) : forestWeight w F ∈ S :=
  prod_mem h

/-- Nonnegative weights give a nonnegative weight. -/
theorem forestWeight_nonneg {R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R]
    [PosMulMono R] {w : Sym2 V → R} {F : Finset (Sym2 V)} (h : ∀ e ∈ F, 0 ≤ w e) :
    0 ≤ forestWeight w F :=
  prod_nonneg h

/-- Positive weights give a positive weight. -/
theorem forestWeight_pos {R : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulStrictMono R] [Nontrivial R] {w : Sym2 V → R} {F : Finset (Sym2 V)}
    (h : ∀ e ∈ F, 0 < w e) : 0 < forestWeight w F :=
  prod_pos h

end ForestWeight

/-- The edge set of a spanning tree of `G` is one of the spanning trees of `G`. -/
theorem IsTree.edgeFinset_mem_spanningTrees {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (hTG : T ≤ G) : T.edgeFinset ∈ G.spanningTrees := by
  rw [mem_spanningTrees, coe_edgeFinset, fromEdgeSet_edgeSet]
  exact ⟨edgeFinset_subset_edgeFinset.2 hTG, hT⟩

/-- **Single roots.** The forests rooted at a single vertex are the spanning trees. -/
@[simp]
theorem rootedForests_singleton (q : V) : G.rootedForests {q} = G.spanningTrees := by
  ext F
  simp only [mem_rootedForests, mem_spanningTrees, and_congr_right_iff]
  intro _
  set H := fromEdgeSet (F : Set (Sym2 V))
  -- Every vertex is joined to the root `q` exactly when `H` is connected.
  have key : ∀ v, (∃! r, r ∈ ({q} : Finset V) ∧ H.Reachable v r) ↔ H.Reachable v q := fun v =>
    ⟨fun ⟨r, ⟨hr, h⟩, _⟩ => mem_singleton.1 hr ▸ h,
      fun h => ⟨q, ⟨mem_singleton_self q, h⟩, fun r hr => mem_singleton.1 hr.1⟩⟩
  simp only [key]
  refine ⟨fun ⟨hA, h⟩ => ⟨(connected_iff_exists_forall_reachable _).2 ⟨q, fun v => (h v).symm⟩, hA⟩,
    fun hT => ⟨hT.isAcyclic, fun v => hT.connected.preconnected v q⟩⟩

/-- On a nonempty vertex type no forest is rooted at the empty set. -/
@[simp]
theorem rootedForests_empty [Nonempty V] : G.rootedForests ∅ = ∅ := by
  ext F
  simp

/-- The only forest rooted at the whole vertex set is the empty one. -/
@[simp]
theorem rootedForests_univ [Fintype V] : G.rootedForests univ = {∅} := by
  ext F
  simp only [mem_rootedForests, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨hF, -, h⟩
    -- An edge `uv` of `F` would join `u` to the two roots `u` and `v`.
    refine eq_empty_of_forall_notMem fun e he => ?_
    induction e using Sym2.ind with | _ u v
    have huv : u ≠ v := (G.mem_edgeSet.1 (mem_edgeFinset.1 (hF he))).ne
    have hadj : (fromEdgeSet (F : Set (Sym2 V))).Adj u v := (fromEdgeSet_adj _).2 ⟨he, huv⟩
    exact huv ((h u).unique Reachable.rfl hadj.reachable)
  · rintro rfl
    simp [reachable_bot]

/-- A graph has a spanning tree if and only if it is connected. -/
theorem numSpanningTrees_pos_iff : 0 < G.numSpanningTrees ↔ G.Connected := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨T, hT⟩ := card_pos.1 h
    rw [mem_spanningTrees] at hT
    exact hT.2.connected.mono
      ((fromEdgeSet_le _).2 (Set.sdiff_subset.trans fun e he => mem_edgeFinset.1 (hT.1 he)))
  · obtain ⟨T, hTG, hT⟩ := h.exists_isTree_le
    have : Fintype T.edgeSet :=
      ((Set.toFinite G.edgeSet).subset (edgeSet_mono hTG)).fintype
    exact card_pos.2 ⟨_, hT.edgeFinset_mem_spanningTrees hTG⟩

/-- The set of spanning trees of a graph is nonempty if and only if the graph is connected. -/
theorem spanningTrees_nonempty_iff : G.spanningTrees.Nonempty ↔ G.Connected := by
  rw [← numSpanningTrees_pos_iff, numSpanningTrees_def, card_pos]

/-- **Forests with unique roots by counting.** A finite graph is acyclic and joins every vertex to
exactly one vertex of `R` exactly when it joins every vertex to some vertex of `R` and has
`n - #R` edges, `n` the number of vertices. -/
theorem isAcyclic_and_existsUnique_reachable_iff [Finite V] (H : SimpleGraph V) (R : Finset V) :
    (H.IsAcyclic ∧ ∀ v, ∃! r, r ∈ R ∧ H.Reachable v r) ↔
      (∀ v, ∃ r ∈ R, H.Reachable v r) ∧ H.edgeSet.ncard + #R = Nat.card V := by
  -- Sending a root to its component is onto when every vertex reaches a root, and then the
  -- roots are unique exactly when it is one-to-one.
  let φ : R → H.ConnectedComponent := fun r => H.connectedComponentMk r
  have hsurj (h : ∀ v, ∃ r ∈ R, H.Reachable v r) : φ.Surjective := fun c =>
    c.ind fun v => by
      obtain ⟨r, hr, hvr⟩ := h v
      exact ⟨⟨r, hr⟩, ConnectedComponent.sound hvr.symm⟩
  have huniq (hφ : φ.Injective) (v : V) {r r' : V} (hr : r ∈ R ∧ H.Reachable v r)
      (hr' : r' ∈ R ∧ H.Reachable v r') : r = r' :=
    congrArg Subtype.val (@hφ ⟨r, hr.1⟩ ⟨r', hr'.1⟩
      (ConnectedComponent.sound (hr.2.symm.trans hr'.2)))
  have hR : Nat.card R = #R := Nat.card_eq_finsetCard R
  constructor
  · rintro ⟨hA, h⟩
    have h' : ∀ v, ∃ r ∈ R, H.Reachable v r := fun v =>
      (h v).exists.imp fun _ hr => ⟨hr.1, hr.2⟩
    have hinj : φ.Injective := fun r r' hrr' =>
      Subtype.ext ((h r).unique ⟨r.property, .rfl⟩ ⟨r'.property, ConnectedComponent.exact hrr'⟩)
    have hc := Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj h'⟩)
    exact ⟨h', by rw [← hR, hc, hA.ncard_edgeSet_add_card_connectedComponent]⟩
  · rintro ⟨h, hcard⟩
    -- `#R ≥ c ≥ n - m = #R`, so `m + c = n` and the components correspond to the roots.
    have hle := Nat.card_le_card_of_surjective φ (hsurj h)
    have hge := H.card_le_ncard_edgeSet_add_card_connectedComponent
    have hbij := (hsurj h).bijective_of_nat_card_le (by omega)
    refine ⟨isAcyclic_iff_ncard_edgeSet_add_card_connectedComponent.2 (by omega), fun v => ?_⟩
    obtain ⟨r, hr, hvr⟩ := h v
    exact ⟨r, ⟨hr, hvr⟩, fun r' hr' => huniq hbij.1 v hr' ⟨hr, hvr⟩⟩

/-- **The size of a rooted forest.** A forest of a graph on `n` vertices rooted at `R` has
`n - #R` edges. -/
theorem card_add_card_of_mem_rootedForests [Fintype V] {R : Finset V} {F : Finset (Sym2 V)}
    (hF : F ∈ G.rootedForests R) : #F + #R = Fintype.card V := by
  rw [mem_rootedForests] at hF
  have h := ((isAcyclic_and_existsUnique_reachable_iff _ R).1 hF.2).2
  rwa [edgeSet_fromEdgeSet_of_subset fun e he => mem_edgeFinset.1 (hF.1 he), Set.ncard_coe_finset,
    Nat.card_eq_fintype_card] at h

/-- **Rooted forests by counting.** An edge set of `G` is a forest rooted at `R` exactly when it
has `n - #R` edges, `n` the number of vertices, and joins every vertex to some vertex of `R`. -/
theorem mem_rootedForests_iff_card [Fintype V] {R : Finset V} {F : Finset (Sym2 V)} :
    F ∈ G.rootedForests R ↔ F ⊆ G.edgeFinset ∧ #F + #R = Fintype.card V ∧
      ∀ v, ∃ r ∈ R, (fromEdgeSet (F : Set (Sym2 V))).Reachable v r := by
  rw [mem_rootedForests, and_congr_right_iff]
  intro hF
  rw [isAcyclic_and_existsUnique_reachable_iff, edgeSet_fromEdgeSet_of_subset fun e he =>
    mem_edgeFinset.1 (hF he), Set.ncard_coe_finset, Nat.card_eq_fintype_card, and_comm]

/-- **Forests with one vertex that is not a root.** The forests rooted at all vertices but `x` are
the single edges of `G` at `x`. -/
theorem rootedForests_univ_erase [Fintype V] [DecidableEq V] (x : V) [Fintype (G.neighborSet x)] :
    G.rootedForests (univ.erase x) = (G.neighborFinset x).image fun y => {s(x, y)} := by
  ext F
  simp only [mem_rootedForests_iff_card, mem_image, mem_neighborFinset, mem_erase, mem_univ,
    and_true]
  constructor
  · rintro ⟨hF, hcard, h⟩
    rw [card_erase_of_mem (mem_univ x), card_univ] at hcard
    have := Fintype.card_pos_iff.2 ⟨x⟩
    obtain ⟨e, rfl⟩ := card_eq_one.1 (show #F = 1 by omega)
    -- The first edge of a path from `x` to a root is the only edge of the forest.
    obtain ⟨r, hr, ⟨p⟩⟩ := h x
    cases p with
    | nil => exact absurd rfl hr
    | cons hadj _ =>
      obtain rfl := mem_singleton.1 (mem_coe.1 ((fromEdgeSet_adj _).1 hadj).1)
      exact ⟨_, G.mem_edgeSet.1 (mem_edgeFinset.1 (hF (mem_singleton_self _))), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by simpa using hy, ?_, fun v => ?_⟩
    · rw [card_singleton, add_comm, card_erase_add_one (mem_univ x), card_univ]
    · rcases eq_or_ne v x with rfl | hv
      · exact ⟨y, hy.ne', ((fromEdgeSet_adj _).2 ⟨by simp, hy.ne⟩).reachable⟩
      · exact ⟨v, hv, .rfl⟩

/-- A spanning tree of a graph on `n` vertices has `n - 1` edges. -/
theorem card_add_one_of_mem_spanningTrees [Fintype V] {T : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTrees) : #T + 1 = Fintype.card V := by
  rw [mem_spanningTrees] at hT
  have h := (isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.1 hT.2).2
  rwa [edgeSet_fromEdgeSet_of_subset fun e he => mem_edgeFinset.1 (hT.1 he), Set.ncard_coe_finset,
    Nat.card_eq_fintype_card] at h

section TwoRoots

variable [DecidableEq V] {a z : V}

/-- **Forests with two roots.** For distinct `a` and `z`, an edge set of `G` is a forest rooted at
`{a, z}` exactly when it spans an acyclic graph in which every vertex is joined to `a` or to `z`,
but not to both. -/
theorem mem_rootedForests_pair_iff {F : Finset (Sym2 V)} (h : a ≠ z) :
    F ∈ G.rootedForests {a, z} ↔ F ⊆ G.edgeFinset ∧ (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic ∧
      ∀ v, ((fromEdgeSet (F : Set (Sym2 V))).Reachable v a ↔
        ¬(fromEdgeSet (F : Set (Sym2 V))).Reachable v z) := by
  rw [mem_rootedForests]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun v => ?_
  simp only [ExistsUnique, mem_insert, mem_singleton]
  constructor
  · rintro ⟨r, ⟨hr, hvr⟩, hu⟩
    refine ⟨fun hva hvz => h ((hu a ⟨.inl rfl, hva⟩).trans (hu z ⟨.inr rfl, hvz⟩).symm),
      fun hvz => ?_⟩
    rcases hr with rfl | rfl
    exacts [hvr, absurd hvr hvz]
  · intro hv
    by_cases hvz : (fromEdgeSet (F : Set (Sym2 V))).Reachable v z
    · exact ⟨z, ⟨.inr rfl, hvz⟩, fun r ⟨hr, hvr⟩ => hr.resolve_left fun hra =>
        hv.1 (hra ▸ hvr) hvz⟩
    · exact ⟨a, ⟨.inl rfl, hv.2 hvz⟩, fun r ⟨hr, hvr⟩ => hr.resolve_right fun hrz =>
        hvz (hrz ▸ hvr)⟩

/-- In a forest rooted at `{a, z}` with `a ≠ z`, a vertex is joined to `a` exactly when it is not
joined to `z`. -/
theorem reachable_iff_not_reachable_of_mem_rootedForests_pair {F : Finset (Sym2 V)}
    (hF : F ∈ G.rootedForests {a, z}) (h : a ≠ z) (v : V) :
    (fromEdgeSet (F : Set (Sym2 V))).Reachable v a ↔
      ¬(fromEdgeSet (F : Set (Sym2 V))).Reachable v z :=
  ((mem_rootedForests_pair_iff h).1 hF).2.2 v

/-- **Moving both roots within their trees.** A forest rooted at `{a, z}`, with `a ≠ z`, is also
rooted at `{x, y}` whenever it joins `x` to `a` and `y` to `z`. -/
theorem mem_rootedForests_pair_of_reachable_of_reachable {F : Finset (Sym2 V)}
    {x y : V} (hF : F ∈ G.rootedForests {a, z}) (h : a ≠ z)
    (hx : (fromEdgeSet (F : Set (Sym2 V))).Reachable x a)
    (hy : (fromEdgeSet (F : Set (Sym2 V))).Reachable y z) : F ∈ G.rootedForests {x, y} := by
  have key := reachable_iff_not_reachable_of_mem_rootedForests_pair hF h
  refine mem_rootedForests.2 ⟨(mem_rootedForests.1 hF).1, (mem_rootedForests.1 hF).2.1,
    fun v => ?_⟩
  simp only [mem_insert, mem_singleton]
  by_cases hva : (fromEdgeSet (F : Set (Sym2 V))).Reachable v a
  · refine ⟨x, ⟨.inl rfl, hva.trans hx.symm⟩, fun r ⟨hr, hvr⟩ => hr.resolve_right ?_⟩
    rintro rfl
    exact (key v).1 hva (hvr.trans hy)
  · have hvz := not_not.1 (mt (key v).2 hva)
    refine ⟨y, ⟨.inr rfl, hvz.trans hy.symm⟩, fun r ⟨hr, hvr⟩ => hr.resolve_left ?_⟩
    rintro rfl
    exact hva (hvr.trans hx)

/-- **Moving a root within its tree.** A forest rooted at `{a, z}`, with `a ≠ z`, is also rooted at
`{x, z}` for every vertex `x` that it joins to `a`. -/
theorem mem_rootedForests_pair_of_reachable {F : Finset (Sym2 V)} {x : V}
    (hF : F ∈ G.rootedForests {a, z}) (h : a ≠ z)
    (hxa : (fromEdgeSet (F : Set (Sym2 V))).Reachable x a) : F ∈ G.rootedForests {x, z} :=
  mem_rootedForests_pair_of_reachable_of_reachable hF h hxa .rfl

/-- **Two-component forests by their three marked vertices.** For a vertex `x` and roots `a ≠ z`
with `x ≠ z`, the forests rooted at `{a, z}` that join `x` to `a` are the forests rooted at `{x, z}`
that join `a` to `x`: both are the acyclic edge sets with two components, one containing `a` and
`x`, the other `z`. -/
theorem filter_rootedForests_pair_reachable_eq {x : V}
    [DecidablePred fun F : Finset (Sym2 V) => (fromEdgeSet (F : Set (Sym2 V))).Reachable x a]
    [DecidablePred fun F : Finset (Sym2 V) => (fromEdgeSet (F : Set (Sym2 V))).Reachable a x]
    (h : a ≠ z) (hxz : x ≠ z) :
    {F ∈ G.rootedForests {a, z} |
        (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x a} =
      {F ∈ G.rootedForests {x, z} |
        (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a x} := by
  ext F
  simp only [mem_filter]
  exact ⟨fun ⟨hF, hxa⟩ => ⟨mem_rootedForests_pair_of_reachable hF h hxa, hxa.symm⟩,
    fun ⟨hF, hax⟩ => ⟨mem_rootedForests_pair_of_reachable hF hxz hax, hax.symm⟩⟩

/-- **Splitting the forests with two roots by a third vertex.** For roots `a ≠ z` and weights `w`
in an additive commutative monoid, the total weight of the forests rooted at `{a, z}` is the weight
of those joining a given vertex `x` to `a` plus the weight of those joining `x` to `z`. -/
theorem sum_rootedForests_pair_eq_add {K : Type*} [AddCommMonoid K] (w : Finset (Sym2 V) → K)
    (h : a ≠ z) (x : V)
    [DecidablePred fun F : Finset (Sym2 V) => (fromEdgeSet (F : Set (Sym2 V))).Reachable x a]
    [DecidablePred fun F : Finset (Sym2 V) => (fromEdgeSet (F : Set (Sym2 V))).Reachable x z] :
    ∑ F ∈ G.rootedForests {a, z}, w F =
      ∑ F ∈ G.rootedForests {a, z} with
          (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x a, w F +
        ∑ F ∈ G.rootedForests {a, z} with
          (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x z, w F := by
  rw [← sum_filter_add_sum_filter_not (G.rootedForests {a, z})
    (fun F => (fromEdgeSet (F : Set (Sym2 V))).Reachable x a) w]
  congr 1
  refine sum_congr (filter_congr fun F hF => ?_) fun _ _ => rfl
  rw [reachable_iff_not_reachable_of_mem_rootedForests_pair hF h, not_not]

end TwoRoots

section EdgeDeletion

variable [DecidableEq V] {a z : V}

/-- A walk in the spanning subgraph of `insert s(a, z) F` can only leave the components of `a` and
`z` in that of `F` along `s(a, z)`: if it ends in one of them, it starts in one of them. -/
private theorem reachable_or_reachable_of_walk {F : Finset (Sym2 V)} {u v : V}
    (p : (fromEdgeSet ((insert s(a, z) F : Finset (Sym2 V)) : Set (Sym2 V))).Walk v u)
    (hu : (fromEdgeSet (F : Set (Sym2 V))).Reachable u a ∨
      (fromEdgeSet (F : Set (Sym2 V))).Reachable u z) :
    (fromEdgeSet (F : Set (Sym2 V))).Reachable v a ∨
      (fromEdgeSet (F : Set (Sym2 V))).Reachable v z := by
  induction p with
  | nil => exact hu
  | @cons x y _ hxy _ ih =>
    rw [fromEdgeSet_adj, coe_insert, Set.mem_insert_iff, mem_coe] at hxy
    obtain ⟨he | he, hne⟩ := hxy
    · rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [Or.inl .rfl, Or.inr .rfl]
    · have hxy : (fromEdgeSet (F : Set (Sym2 V))).Adj x y := (fromEdgeSet_adj _).2 ⟨he, hne⟩
      exact (ih hu).imp hxy.reachable.trans hxy.reachable.trans

/-- An edge `s(a, z)` with `a ≠ z` does not lie in a forest rooted at `{a, z}`, since the forest
joins `a` to only one of the two roots. -/
theorem notMem_of_mem_rootedForests_pair {F : Finset (Sym2 V)} (hF : F ∈ G.rootedForests {a, z})
    (h : a ≠ z) : s(a, z) ∉ F := fun he =>
  h ((mem_rootedForests.1 hF).2.2 a |>.unique ⟨by simp, .rfl⟩
    ⟨by simp, ((fromEdgeSet_adj _).2 ⟨he, h⟩).reachable⟩)

/-- **Deleting an edge of a spanning tree.** Deleting an edge `s(a, z)` from a spanning tree leaves
a forest rooted at `{a, z}`. -/
theorem erase_mem_rootedForests_pair {T : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees)
    (he : s(a, z) ∈ T) : T.erase s(a, z) ∈ G.rootedForests {a, z} := by
  have := finite_of_preconnected_fromEdgeSet T.finite_toSet
    (mem_spanningTrees.1 hT).2.connected.preconnected
  have := Fintype.ofFinite V
  have hT' := hT
  rw [← rootedForests_singleton a, mem_rootedForests_iff_card, card_singleton] at hT'
  obtain ⟨hTE, hcard, hreach⟩ := hT'
  have haz : a ≠ z := (G.mem_edgeSet.1 (mem_edgeFinset.1 (hTE he))).ne
  rw [mem_rootedForests_iff_card]
  refine ⟨(erase_subset _ _).trans hTE, ?_, fun v => ?_⟩
  · rw [card_erase_of_mem he, card_pair haz]
    have := card_pos.2 ⟨_, he⟩
    omega
  · obtain ⟨r, hr, hvr⟩ := hreach v
    rw [mem_singleton.1 hr, ← insert_erase he] at hvr
    rcases reachable_or_reachable_of_walk hvr.some (Or.inl .rfl) with h | h
    exacts [⟨a, by simp, h⟩, ⟨z, by simp, h⟩]

/-- **Joining the two trees of a forest.** Adding an edge `s(a, z)` of `G` to a forest rooted at
`{a, z}` gives a spanning tree. -/
theorem insert_mem_spanningTrees {F : Finset (Sym2 V)} (hF : F ∈ G.rootedForests {a, z})
    (h : G.Adj a z) : insert s(a, z) F ∈ G.spanningTrees := by
  have hnotMem := notMem_of_mem_rootedForests_pair hF h.ne
  have hle : fromEdgeSet (F : Set (Sym2 V)) ≤
      fromEdgeSet ((insert s(a, z) F : Finset (Sym2 V)) : Set (Sym2 V)) :=
    fromEdgeSet_mono (by simp)
  have hza : (fromEdgeSet ((insert s(a, z) F : Finset (Sym2 V)) : Set (Sym2 V))).Adj z a :=
    (fromEdgeSet_adj _).2 ⟨by simp [Sym2.eq_swap], h.ne.symm⟩
  have hreach (v : V) :
      (fromEdgeSet ((insert s(a, z) F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v a := by
    obtain ⟨r, ⟨hr, hvr⟩, -⟩ := (mem_rootedForests.1 hF).2.2 v
    rcases mem_insert.1 hr with rfl | hr
    · exact hvr.mono hle
    · rw [mem_singleton.1 hr] at hvr
      exact (hvr.mono hle).trans hza.reachable
  have := finite_of_preconnected_fromEdgeSet (insert s(a, z) F).finite_toSet
    ((connected_iff_exists_forall_reachable _).2 ⟨a, fun v => (hreach v).symm⟩).preconnected
  have := Fintype.ofFinite V
  rw [mem_rootedForests_iff_card, card_pair h.ne] at hF
  rw [← rootedForests_singleton a, mem_rootedForests_iff_card, card_insert_of_notMem hnotMem,
    card_singleton]
  exact ⟨insert_subset (mem_edgeFinset.2 h) hF.1, by omega,
    fun v => ⟨a, mem_singleton_self a, hreach v⟩⟩

/-- **Spanning trees through an edge, by the forest left.** For an edge `s(a, z)` of `G`, a property
`p` of edge sets and weights `w` in a commutative semiring, the total weight of the spanning trees
`T` through `s(a, z)` for which `T` with `s(a, z)` deleted satisfies `p` is `w s(a, z)` times the
total weight of the forests rooted at `{a, z}` satisfying `p`: deleting `s(a, z)` is a bijection
between the two. -/
theorem sum_filter_spanningTrees_eq_mul_sum_filter_rootedForests {K : Type*} [CommSemiring K]
    (w : Sym2 V → K) (h : G.Adj a z) (p : Finset (Sym2 V) → Prop) [DecidablePred p] :
    ∑ T ∈ G.spanningTrees with s(a, z) ∈ T ∧ p (T.erase s(a, z)), forestWeight w T =
      w s(a, z) * ∑ F ∈ G.rootedForests {a, z} with p F, forestWeight w F := by
  rw [mul_sum]
  refine sum_nbij' (fun T => T.erase s(a, z)) (insert s(a, z)) (fun T hT => ?_)
    (fun F hF => ?_) (fun T hT => ?_) (fun F hF => ?_) (fun T hT => ?_)
  · obtain ⟨hT, he, hp⟩ := mem_filter.1 hT
    exact mem_filter.2 ⟨erase_mem_rootedForests_pair hT he, hp⟩
  · obtain ⟨hF, hp⟩ := mem_filter.1 hF
    rw [mem_filter, erase_insert (notMem_of_mem_rootedForests_pair hF h.ne)]
    exact ⟨insert_mem_spanningTrees hF h, mem_insert_self _ _, hp⟩
  · exact insert_erase (mem_filter.1 hT).2.1
  · exact erase_insert (notMem_of_mem_rootedForests_pair (mem_filter.1 hF).1 h.ne)
  · exact (mul_forestWeight_erase w (mem_filter.1 hT).2.1).symm

/-- **Spanning trees through an edge.** For an edge `s(a, z)` of `G` and weights `w` in a
commutative semiring, the total weight of the spanning trees containing `s(a, z)` is `w s(a, z)`
times the total weight of the forests rooted at `{a, z}`: deleting `s(a, z)` is a bijection
between the two. -/
theorem sum_filter_spanningTrees_eq_mul_sum_rootedForests {K : Type*} [CommSemiring K]
    (w : Sym2 V → K) (h : G.Adj a z) :
    ∑ T ∈ G.spanningTrees with s(a, z) ∈ T, forestWeight w T =
      w s(a, z) * ∑ F ∈ G.rootedForests {a, z}, forestWeight w F := by
  simpa using G.sum_filter_spanningTrees_eq_mul_sum_filter_rootedForests w h fun _ => True

end EdgeDeletion

section Reroot

/-- An edge of a spanning tree joins two distinct adjacent vertices of `G`. -/
theorem adj_of_mk_mem_spanningTrees {T : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees) {a b : V}
    (he : s(a, b) ∈ T) : G.Adj a b :=
  G.mem_edgeSet.1 (mem_edgeFinset.1 ((mem_spanningTrees.1 hT).1 he))

/-- A graph with finitely many edges and a spanning tree has finitely many vertices. -/
theorem finite_of_mem_spanningTrees {T : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees) : Finite V :=
  (numSpanningTrees_pos_iff.1 (card_pos.2 ⟨T, hT⟩)).preconnected.finite_edgeSet_iff_finite.1
    G.edgeSet.toFinite

/-- A graph with a forest rooted at a finite set `R` has finitely many vertices: every vertex
outside `R` lies on an edge of the forest. -/
theorem finite_of_mem_rootedForests {R : Finset V} {F : Finset (Sym2 V)}
    (hF : F ∈ G.rootedForests R) : Finite V := by
  have hs : (fromEdgeSet (F : Set (Sym2 V))).support.Finite :=
    finite_edgeSet_iff_finite_support.1 (F.finite_toSet.subset (by
      rw [edgeSet_fromEdgeSet]
      exact Set.sdiff_subset))
  refine Set.finite_univ_iff.1 ((R.finite_toSet.union hs).subset fun v _ => ?_)
  obtain ⟨r, ⟨hr, hvr⟩, -⟩ := (mem_rootedForests.1 hF).2.2 v
  by_cases hv : v = r
  · exact .inl (hv ▸ hr)
  · exact .inr (mem_support_of_reachable hv hvr)

variable [DecidableEq V]

open Classical in
/-- **Moving the root of a tree.** The edge set obtained from `T` when its root moves from `r` to
`r'`: if `r' = r` nothing changes; otherwise `s(r, r')` is added and the edges at `r'` whose
deletion separates `r'` from `r` are deleted. For a spanning tree `T` and `r ≠ r'` exactly one edge
is deleted, the first edge of the path of `T` from `r'` to `r`
(`SimpleGraph.treeStep_eq_insert_erase`), and if `s(r, r')` is an edge of `G` the result is again a
spanning tree (`SimpleGraph.treeStep_mem_spanningTrees`). With the edges oriented towards the root,
this is the forward procedure of Lyons and Peres. -/
noncomputable def treeStep (T : Finset (Sym2 V)) (r r' : V) : Finset (Sym2 V) :=
  if r' = r then T
  else insert s(r, r') {e ∈ T | r' ∉ e ∨
    (fromEdgeSet ((T.erase e : Finset (Sym2 V)) : Set (Sym2 V))).Reachable r' r}

/-- Moving the root to where it already is changes nothing. -/
@[simp]
theorem treeStep_self (T : Finset (Sym2 V)) (r : V) : treeStep T r r = T := by
  simp [treeStep]

open Classical in
/-- Moving the root from `r` to `r' ≠ r` adds `s(r, r')` and deletes the edges at `r'` whose
deletion separates `r'` from `r`. -/
theorem treeStep_of_ne (T : Finset (Sym2 V)) {r r' : V} (h : r' ≠ r) :
    treeStep T r r' = insert s(r, r') {e ∈ T | r' ∉ e ∨
      (fromEdgeSet ((T.erase e : Finset (Sym2 V)) : Set (Sym2 V))).Reachable r' r} := by
  simp only [treeStep, h, ↓reduceIte]

/-- Moving the root from `r` to `r' ≠ r` adds the edge `s(r, r')`. -/
theorem mk_mem_treeStep (T : Finset (Sym2 V)) {r r' : V} (h : r' ≠ r) :
    s(r, r') ∈ treeStep T r r' := by
  rw [treeStep_of_ne T h]
  exact mem_insert_self _ _

/-- **The two sides of an edge of a spanning tree.** Deleting an edge `s(a, z)` of a spanning tree
joins every vertex to exactly one of `a` and `z`. -/
theorem reachable_erase_iff_not_reachable_erase {T : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees)
    {a z : V} (he : s(a, z) ∈ T) (x : V) :
    (fromEdgeSet ((T.erase s(a, z) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x a ↔
      ¬(fromEdgeSet ((T.erase s(a, z) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x z :=
  reachable_iff_not_reachable_of_mem_rootedForests_pair (erase_mem_rootedForests_pair hT he)
    (adj_of_mk_mem_spanningTrees hT he).ne x

/-- **Joining a forest with two roots at another vertex.** Adding an edge `s(b, z)` of `G` to a
forest rooted at `{a, z}`, `a ≠ z`, in which `b` is joined to `a`, gives a spanning tree. For
`b = a` this is `SimpleGraph.insert_mem_spanningTrees`. -/
theorem insert_mem_spanningTrees_of_reachable {F : Finset (Sym2 V)} {a b z : V}
    (hF : F ∈ G.rootedForests {a, z}) (haz : a ≠ z)
    (hab : (fromEdgeSet (F : Set (Sym2 V))).Reachable a b) (h : G.Adj b z) :
    insert s(b, z) F ∈ G.spanningTrees :=
  insert_mem_spanningTrees (mem_rootedForests_pair_of_reachable hF haz hab.symm) h

/-- **The first edge towards a vertex.** For a spanning tree `T` and vertices `x ≠ v`, exactly one
edge `s(w, v)` of `T` at `v` leaves `x` joined to `w` when it is deleted: the first edge of the
path of `T` from `v` to `x`. -/
theorem existsUnique_mk_mem_reachable_erase {T : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees)
    {x v : V} (hxv : x ≠ v) :
    ∃! w, s(w, v) ∈ T ∧
      (fromEdgeSet ((T.erase s(w, v) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x w := by
  have hTr := (mem_spanningTrees.1 hT).2
  -- Deleting an edge of `T` is deleting it from the spanning subgraph of `T`.
  have hdel (e : Sym2 V) : fromEdgeSet ((T.erase e : Finset (Sym2 V)) : Set (Sym2 V)) =
      (fromEdgeSet (T : Set (Sym2 V))).deleteEdges {e} := by
    rw [deleteEdges_fromEdgeSet, coe_erase]
  -- Existence: `x` lies on the side of some neighbour `w` of `v`.
  obtain ⟨w, hvw, hwx⟩ := (hTr.connected.preconnected v x).exists_adj_reachable_deleteEdges hxv
  have hw : s(w, v) ∈ T := by
    rw [Sym2.eq_swap]
    exact mem_coe.1 ((fromEdgeSet_adj _).1 hvw).1
  refine ⟨w, ⟨hw, by rw [hdel]; exact hwx.symm⟩, fun w' ⟨hw', hxw'⟩ => ?_⟩
  -- Uniqueness: such an edge `s(w', v)` is the last edge of the path of `T` from `x` to `v`.
  obtain ⟨p, hp⟩ := (hTr.connected.preconnected x v).some.toPath
  have hlast {u} (hu : s(u, v) ∈ T)
      (hxu : (fromEdgeSet ((T.erase s(u, v) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x u) :
      u = p.penultimate := by
    have hxv' := (reachable_erase_iff_not_reachable_erase hT hu x).1 hxu
    rw [hdel] at hxv'
    have hadj : (fromEdgeSet (T : Set (Sym2 V))).Adj v u :=
      (fromEdgeSet_adj _).2 ⟨mem_coe.2 (Sym2.eq_swap ▸ hu), (adj_of_mk_mem_spanningTrees hT hu).ne'⟩
    exact hTr.isAcyclic.eq_penultimate_of_adj_end hp hadj
      (p.fst_mem_support_of_mem_edges (p.mem_edges_of_not_reachable_deleteEdges hxv'))
  exact (hlast hw' hxw').trans (hlast hw (by rw [hdel]; exact hwx.symm)).symm

/-- **Moving the root of a spanning tree.** For a spanning tree `T` and the first edge `s(w, r')`
of the path of `T` from `r'` to `r` (so `r ≠ r'`), characterized as the edge at `r'` whose deletion
leaves `r` joined to `w` (`SimpleGraph.existsUnique_mk_mem_reachable_erase`), moving the root from
`r` to `r'` replaces `s(w, r')` by `s(r, r')`. -/
theorem treeStep_eq_insert_erase {T : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees) {r r' w : V}
    (hw : s(w, r') ∈ T)
    (hrw : (fromEdgeSet ((T.erase s(w, r') : Finset (Sym2 V)) : Set (Sym2 V))).Reachable r w) :
    treeStep T r r' = insert s(r, r') (T.erase s(w, r')) := by
  classical
  -- Deleting `s(w, r')` separates `r` from `r'`, so `r ≠ r'`.
  have h : r ≠ r' := fun h => (reachable_erase_iff_not_reachable_erase hT hw r).1 hrw (h ▸ .rfl)
  rw [treeStep_of_ne T h.symm]
  congr 1
  ext e
  rw [mem_filter, mem_erase]
  by_cases he : e ∈ T
  swap
  · simp [he]
  simp only [he, true_and, and_true]
  by_cases hr' : r' ∈ e
  swap
  · exact iff_of_true (Or.inl hr') fun h => hr' (h ▸ Sym2.mem_mk_right w r')
  obtain ⟨u, rfl⟩ : ∃ u, e = s(u, r') := (Sym2.mem_iff_exists.1 hr').imp fun u h => h.trans
    Sym2.eq_swap
  rw [ne_eq, Sym2.congr_left, or_iff_right (not_not.2 hr')]
  constructor
  · -- Deleting `s(w, r')` separates `r` from `r'`.
    rintro hr rfl
    exact (reachable_erase_iff_not_reachable_erase hT hw r).1 hrw hr.symm
  · -- An edge `s(u, r')` whose deletion separates `r'` from `r` is the first edge `s(w, r')`.
    refine fun huw => by_contra fun hr => huw ?_
    exact (existsUnique_mk_mem_reachable_erase hT h).unique
      ⟨he, (reachable_erase_iff_not_reachable_erase hT he r).2 fun h => hr h.symm⟩ ⟨hw, hrw⟩

/-- **Moving the root along a tree edge.** If `s(r, r')` is an edge of the spanning tree `T`, then
moving the root from `r` to `r'` leaves `T` unchanged. -/
theorem treeStep_of_mk_mem {T : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees) {r r' : V}
    (h : s(r, r') ∈ T) : treeStep T r r' = T := by
  rw [treeStep_eq_insert_erase hT h .rfl, insert_erase h]

/-- **Moving the root along an edge.** If `T` is a spanning tree and `s(r, r')` is an edge of `G`,
then `treeStep T r r'` is again a spanning tree. -/
theorem treeStep_mem_spanningTrees {T : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees) {r r' : V}
    (h : G.Adj r r') : treeStep T r r' ∈ G.spanningTrees := by
  obtain ⟨w, ⟨hw, hrw⟩, -⟩ := existsUnique_mk_mem_reachable_erase hT h.ne
  rw [treeStep_eq_insert_erase hT hw hrw]
  exact insert_mem_spanningTrees_of_reachable (erase_mem_rootedForests_pair hT hw)
    (adj_of_mk_mem_spanningTrees hT hw).ne hrw.symm h

end Reroot

section VertexDeletion

variable {H : SimpleGraph (Option V)} {T : Finset (Sym2 (Option V))} {R : Finset V}

/-- Let the edges of `T` at the vertex `none` be those joining it to the vertices of `R`, and let
`F` consist of the edges of `T` between vertices of `V`. Then a vertex `v` is joined to `none` in
the spanning subgraph of `T` exactly when it is joined to some vertex of `R` in that of `F`. -/
private theorem reachable_some_none_iff {F : Finset (Sym2 V)}
    (hF : ∀ a b, s(a, b) ∈ F ↔ s(some a, some b) ∈ T) (hT : ∀ v, s(none, some v) ∈ T ↔ v ∈ R)
    (v : V) :
    (fromEdgeSet (T : Set (Sym2 (Option V)))).Reachable (some v) none ↔
      ∃ r ∈ R, (fromEdgeSet (F : Set (Sym2 V))).Reachable v r := by
  have hadj (a b : V) : (fromEdgeSet (F : Set (Sym2 V))).Adj a b ↔
      (fromEdgeSet (T : Set (Sym2 (Option V)))).Adj (some a) (some b) := by simp [hF]
  constructor
  · -- Follow a walk from `v` until it first enters `none`, which it does from a vertex of `R`.
    rintro ⟨p⟩
    generalize hx : some v = x at p
    generalize hy : (none : Option V) = y at p
    induction p generalizing v with
    | nil => simp [← hy] at hx
    | @cons _ u _ hvu _ ih =>
      subst hx
      cases u with
      | none =>
        rw [fromEdgeSet_adj, mem_coe, Sym2.eq_swap] at hvu
        exact ⟨v, (hT v).1 hvu.1, .rfl⟩
      | some u =>
        obtain ⟨r, hr, hur⟩ := ih u rfl hy
        exact ⟨r, hr, ((hadj v u).2 hvu).reachable.trans hur⟩
  · rintro ⟨r, hr, hvr⟩
    have hr' : (fromEdgeSet (T : Set (Sym2 (Option V)))).Adj none (some r) :=
      (fromEdgeSet_adj _).2 ⟨(hT r).2 hr, by simp⟩
    exact (hvr.map ⟨some, (hadj _ _).1⟩).trans hr'.symm.reachable

/-- If the edges of `T` at the vertex `none` are those joining it to the vertices of `R`, then `T`
has `#R` more edges than remain after deleting the edges at `none`. -/
private theorem card_preimage_some_add_card (hnone : s(none, none) ∉ T)
    (hT : ∀ v, s(none, some v) ∈ T ↔ v ∈ R) :
    #(T.preimage (Sym2.map some) (Sym2.map.injective (Option.some_injective V)).injOn) + #R =
      #T := by
  classical
  have hinj : Function.Injective fun v : V => s(none, some v) := fun u v huv => by
    simpa using huv
  have hR : {e ∈ T | e ∉ Set.range (Sym2.map some)} = R.image fun v => s(none, some v) := by
    ext e
    induction e using Sym2.ind with | _ a b
    -- The edges `s(none, some v)` are not in the range, and the edges `s(some a, some b)` are.
    have hrange (a b : V) : s(some a, some b) ∈ Set.range (Sym2.map (some : V → Option V)) :=
      ⟨s(a, b), Sym2.map_mk _ _ _⟩
    have hrange' (v : V) : s(none, some v) ∉ Set.range (Sym2.map (some : V → Option V)) := by
      rintro ⟨e, he⟩
      have := Sym2.mem_mk_left none (some v)
      simp [← he, Sym2.mem_map] at this
    cases a <;> cases b <;>
      simp [hnone, hT, hrange, hrange', Sym2.eq_swap (a := some _) (b := none), -Set.mem_range]
  rw [card_preimage, ← card_filter_add_card_filter_not (s := T) (· ∈ Set.range (Sym2.map some)),
    hR, card_image_of_injective R hinj]

variable [Fintype H.edgeSet] [Fintype (H.comap some).edgeSet]

/-- **Deleting a vertex of a spanning tree.** Let `T` be a set of edges of a graph `H` on
`Option V` whose edges at the vertex `none` are those joining it to the vertices of `R`. Then `T` is
a spanning tree of `H` exactly when deleting `none` and its edges leaves a forest rooted at `R` of
the graph that `H` induces on `V`. -/
theorem mem_spanningTrees_iff_preimage_some_mem_rootedForests (hTH : T ⊆ H.edgeFinset)
    (hT : ∀ v, s(none, some v) ∈ T ↔ v ∈ R) :
    T ∈ H.spanningTrees ↔
      T.preimage (Sym2.map some) (Sym2.map.injective (Option.some_injective V)).injOn ∈
        (H.comap some).rootedForests R := by
  have hF : T.preimage (Sym2.map some) (Sym2.map.injective (Option.some_injective V)).injOn ⊆
      (H.comap some).edgeFinset := fun e => by
    induction e using Sym2.ind with | _ a b
    simpa using @hTH s(some a, some b)
  have hnone : s(none, none) ∉ T := fun h => by simpa using hTH h
  -- Both sides say that `T` joins every vertex to `none`, so both make `V` finite.
  have hreach : (∀ v, ∃ r ∈ R, (fromEdgeSet ((T.preimage (Sym2.map some)
      (Sym2.map.injective (Option.some_injective V)).injOn : Finset (Sym2 V)) :
        Set (Sym2 V))).Reachable v r) ↔
      ∀ x, (fromEdgeSet (T : Set (Sym2 (Option V)))).Reachable x none := by
    rw [Option.forall, and_iff_right .rfl]
    exact forall_congr' fun v => (reachable_some_none_iff (fun _ _ => by simp) hT v).symm
  cases finite_or_infinite V with
  | inl h =>
    have := Fintype.ofFinite V
    rw [← rootedForests_singleton none, mem_rootedForests_iff_card, mem_rootedForests_iff_card,
      hreach, ← card_preimage_some_add_card hnone hT, card_singleton, Fintype.card_option]
    simp [hTH, hF]
  | inr h =>
    have hinf : ¬ ∀ x, (fromEdgeSet (T : Set (Sym2 (Option V)))).Reachable x none := fun hx => by
      have hconn : (fromEdgeSet (T : Set (Sym2 (Option V)))).Connected :=
        (connected_iff_exists_forall_reachable _).2 ⟨none, fun x => (hx x).symm⟩
      have := hconn.preconnected.finite_edgeSet_iff_finite.1
        (T.finite_toSet.subset (by simp [edgeSet_fromEdgeSet, Set.sdiff_subset]))
      exact not_finite (Option V)
    refine iff_of_false (fun h => hinf fun x => ?_) fun h => hinf (hreach.1 fun v => ?_)
    · exact (mem_spanningTrees.1 h).2.connected.preconnected x none
    · exact ((mem_rootedForests.1 h).2.2 v).exists

/-- **Spanning trees by the neighbours of a vertex.** Let `H` be a graph on `Option V` and `R` a set
of neighbours of the vertex `none`. Deleting `none` and its edges is a bijection from the spanning
trees of `H` in which the neighbours of `none` are exactly the vertices of `R` onto the forests
rooted at `R` of the graph that `H` induces on `V`. -/
theorem bijOn_preimage_some_rootedForests (hR : ∀ r ∈ R, H.Adj none (some r)) :
    Set.BijOn (fun T : Finset (Sym2 (Option V)) =>
        T.preimage (Sym2.map some) (Sym2.map.injective (Option.some_injective V)).injOn)
      {T | T ∈ H.spanningTrees ∧ ∀ v, s(none, some v) ∈ T ↔ v ∈ R}
      ((H.comap some).rootedForests R : Set (Finset (Sym2 V))) := by
  classical
  refine ⟨fun T ⟨hT, hTR⟩ => (mem_spanningTrees_iff_preimage_some_mem_rootedForests
    (mem_spanningTrees.1 hT).1 hTR).1 hT, fun T ⟨hT, hTR⟩ T' ⟨hT', hTR'⟩ h => ?_, fun F hF => ?_⟩
  · -- The two trees have the same edges at `none` and the same edges between vertices of `V`.
    have hnone {S : Finset (Sym2 (Option V))} (hS : S ∈ H.spanningTrees) : s(none, none) ∉ S :=
      fun h => by simpa using (mem_spanningTrees.1 hS).1 h
    ext e
    induction e using Sym2.ind with | _ a b
    cases a with
    | none => cases b <;> simp [hnone hT, hnone hT', hTR, hTR']
    | some a =>
      cases b with
      | none => rw [Sym2.eq_swap, hTR, hTR']
      | some b => simpa using Finset.ext_iff.1 h s(a, b)
  · -- Join `none` to every root of `F`.
    let T := F.image (Sym2.map some) ∪ R.image fun v => s(none, some v)
    have hTR (v : V) : s(none, some v) ∈ T ↔ v ∈ R := by simp [T, Sym2.exists]
    have hTF : T.preimage (Sym2.map some)
        (Sym2.map.injective (Option.some_injective V)).injOn = F := by
      ext e
      have he : Sym2.map some e ∉ R.image fun v => s(none, some v) := by
        induction e using Sym2.ind with | _ a b
        simp
      rw [mem_preimage, mem_union, or_iff_left he,
        (Sym2.map.injective (Option.some_injective V)).mem_finset_image]
    have hTH : T ⊆ H.edgeFinset := by
      refine union_subset (image_subset_iff.2 fun e he => ?_) (image_subset_iff.2 fun r hr => ?_)
      · have := (mem_rootedForests.1 hF).1 he
        induction e using Sym2.ind with | _ a b
        simpa using this
      · simpa using hR r hr
    refine ⟨T, ⟨?_, hTR⟩, hTF⟩
    rw [mem_spanningTrees_iff_preimage_some_mem_rootedForests hTH hTR, hTF]
    exact hF

/-- **Rooted forests of the complete graph as trees with one more vertex.** Deleting the vertex
`none` and its edges is a bijection from the trees on `Option V` in which the neighbours of `none`
are exactly the vertices of `R` onto the forests on `V` rooted at `R`. -/
theorem bijOn_preimage_some_rootedForests_top [Fintype (⊤ : SimpleGraph V).edgeSet]
    [Fintype (⊤ : SimpleGraph (Option V)).edgeSet] (R : Finset V) :
    Set.BijOn (fun T : Finset (Sym2 (Option V)) =>
        T.preimage (Sym2.map some) (Sym2.map.injective (Option.some_injective V)).injOn)
      {T | T ∈ (⊤ : SimpleGraph (Option V)).spanningTrees ∧ ∀ v, s(none, some v) ∈ T ↔ v ∈ R}
      ((⊤ : SimpleGraph V).rootedForests R : Set (Finset (Sym2 V))) := by
  have htop : (⊤ : SimpleGraph (Option V)).comap some = ⊤ := comap_top (Option.some_injective V)
  have : Fintype ((⊤ : SimpleGraph (Option V)).comap some).edgeSet := by rwa [htop]
  have h := bijOn_preimage_some_rootedForests (H := ⊤) (R := R) (by simp)
  convert h using 3
  exact htop.symm

variable (H) in
/-- **Spanning trees and rooted forests.** The spanning trees of a graph `H` on `Option V` are
counted by the set `R` of neighbours of the vertex `none`: they are as many as the forests rooted at
`R`, over all sets `R` of neighbours of `none` in `H`, of the graph that `H` induces on `V`. -/
theorem numSpanningTrees_eq_sum_card_rootedForests [Fintype V] [DecidablePred (H.Adj none)] :
    H.numSpanningTrees =
      ∑ R ∈ ({v | H.Adj none (some v)} : Finset V).powerset, #((H.comap some).rootedForests R) := by
  classical
  rw [numSpanningTrees_def, card_eq_sum_card_fiberwise
    (f := fun T => ({v | s(none, some v) ∈ T} : Finset V))]
  · refine sum_congr rfl fun R hR => ?_
    have h := bijOn_preimage_some_rootedForests (H := H) (R := R) fun r hr => by
      simpa using mem_powerset.1 hR hr
    have hfib : ({T ∈ H.spanningTrees | ({v | s(none, some v) ∈ T} : Finset V) = R} :
        Set (Finset (Sym2 (Option V)))) =
          {T | T ∈ H.spanningTrees ∧ ∀ v, s(none, some v) ∈ T ↔ v ∈ R} := by
      simp [Finset.ext_iff]
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, coe_filter, hfib, h.ncard_eq]
  · intro T hT
    refine mem_powerset.2 fun v hv => ?_
    simpa using (mem_spanningTrees.1 hT).1 (mem_filter.1 hv).2

end VertexDeletion

section PathCrossing

variable [DecidableEq V] {T : Finset (Sym2 V)} {a z x y : V}

open Classical in
/-- A forest rooted at `{u, v}` joining `a` to `u` and `v` to `z` is a forest rooted at `{a, z}`
with the same property, and conversely. -/
private theorem filter_rootedForests_pair_reachable_and_reachable {u v : V} (huv : u ≠ v)
    (h : a ≠ z) :
    {F ∈ G.rootedForests {u, v} |
        (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a u ∧
        (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v z} =
      {F ∈ G.rootedForests {a, z} |
        (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a u ∧
        (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v z} := by
  ext F
  simp only [mem_filter]
  exact ⟨fun ⟨hF, hau, hvz⟩ =>
      ⟨mem_rootedForests_pair_of_reachable_of_reachable hF huv hau hvz.symm, hau, hvz⟩,
    fun ⟨hF, hau, hvz⟩ =>
      ⟨mem_rootedForests_pair_of_reachable_of_reachable hF h hau.symm hvz, hau, hvz⟩⟩

open Classical in
/-- The signed crossing of the pair `(x, y)` by the path from `a` to `z` in an edge set `T`: `0`
when `s(x, y) ∉ T`; otherwise, with reachability in `T` with `s(x, y)` deleted, `1` if `a` is
joined to `x` and `y` to `z`, minus `1` if `a` is joined to `y` and `x` to `z`. For a spanning tree
`T` through `s(x, y)` it is `1`, `-1` or `0` as the path of `T` from `a` to `z` crosses `s(x, y)`
from `x` to `y`, from `y` to `x`, or not at all. -/
noncomputable def pathCrossing (T : Finset (Sym2 V)) (a z x y : V) : ℤ :=
  if s(x, y) ∈ T then
    (if (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a x ∧
        (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable y z
      then 1 else 0) -
      (if (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a y ∧
          (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x z
        then 1 else 0)
  else 0

open Classical in
/-- The signed crossing of a pair of `T`, by the sides of its endpoints once it is deleted. -/
theorem pathCrossing_of_mem (h : s(x, y) ∈ T) (a z : V) :
    pathCrossing T a z x y =
      (if (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a x ∧
          (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable y z
        then 1 else 0) -
        (if (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a y ∧
            (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x z
          then 1 else 0) :=
  ite_eq_left h

/-- A pair outside `T` is not crossed. -/
@[simp]
theorem pathCrossing_of_notMem (h : s(x, y) ∉ T) (a z : V) : pathCrossing T a z x y = 0 :=
  ite_eq_right h

/-- The path from a vertex to itself crosses no pair. -/
@[simp]
theorem pathCrossing_self_left (T : Finset (Sym2 V)) (a x y : V) : pathCrossing T a a x y = 0 := by
  by_cases h : s(x, y) ∈ T
  · rw [pathCrossing_of_mem h]
    -- The two conditions are `a ~ x ∧ y ~ a` and `a ~ y ∧ x ~ a`, which agree.
    split_ifs with h₁ h₂ h₂
    · exact sub_self 1
    · exact absurd ⟨h₁.2.symm, h₁.1.symm⟩ h₂
    · exact absurd ⟨h₂.2.symm, h₂.1.symm⟩ h₁
    · exact sub_self 0
  · exact pathCrossing_of_notMem h a a

/-- No path crosses a loop `s(x, x)`. -/
@[simp]
theorem pathCrossing_self_right (T : Finset (Sym2 V)) (a z x : V) : pathCrossing T a z x x = 0 := by
  by_cases h : s(x, x) ∈ T
  · rw [pathCrossing_of_mem h, sub_self]
  · exact pathCrossing_of_notMem h a z

/-- Reversing the path reverses the sign of its crossing. -/
theorem pathCrossing_swap_left (T : Finset (Sym2 V)) (a z x y : V) :
    pathCrossing T z a x y = -pathCrossing T a z x y := by
  by_cases h : s(x, y) ∈ T
  · rw [pathCrossing_of_mem h, pathCrossing_of_mem h, neg_sub]
    -- Exchanging `a` and `z` exchanges the two conditions.
    congr 1 <;> congr 1 <;>
      exact propext ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩
  · rw [pathCrossing_of_notMem h, pathCrossing_of_notMem h, neg_zero]

/-- Reversing the pair reverses the sign of its crossing. -/
theorem pathCrossing_swap_right (T : Finset (Sym2 V)) (a z x y : V) :
    pathCrossing T a z y x = -pathCrossing T a z x y := by
  by_cases h : s(x, y) ∈ T
  · rw [pathCrossing_of_mem h, pathCrossing_of_mem (Sym2.eq_swap ▸ h), Sym2.eq_swap, neg_sub]
  · rw [pathCrossing_of_notMem h, pathCrossing_of_notMem (Sym2.eq_swap ▸ h), neg_zero]

/-- In a spanning tree through `s(x, y)`, deleting `s(x, y)` never leaves `a` with both `x` and
`y`: the two sides of a crossing exclude each other. -/
private theorem not_and_of_mem_spanningTrees (hT : T ∈ G.spanningTrees) (h : s(x, y) ∈ T)
    (a z : V) :
    ¬(((fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a x ∧
        (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable y z) ∧
      ((fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a y ∧
        (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x z)) :=
  fun ⟨⟨hax, _⟩, ⟨hay, _⟩⟩ =>
    (reachable_iff_not_reachable_of_mem_rootedForests_pair (erase_mem_rootedForests_pair hT h)
      (G.mem_edgeSet.1 (mem_edgeFinset.1 ((mem_spanningTrees.1 hT).1 h))).ne x).1 .rfl
      (hax.symm.trans hay)

/-- On a spanning tree through `s(x, y)`, the path from `a` to `z` crosses `(x, y)` from `x` to `y`
exactly when deleting `s(x, y)` leaves `a` with `x` and `y` with `z`. -/
theorem pathCrossing_eq_one_iff (hT : T ∈ G.spanningTrees) (h : s(x, y) ∈ T) (a z : V) :
    pathCrossing T a z x y = 1 ↔
      (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a x ∧
        (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable y z := by
  have hex := not_and_of_mem_spanningTrees hT h a z
  rw [pathCrossing_of_mem h]
  split_ifs <;> simp_all

/-- On a spanning tree through `s(x, y)`, the path from `a` to `z` crosses `(x, y)` from `y` to `x`
exactly when deleting `s(x, y)` leaves `a` with `y` and `x` with `z`. -/
theorem pathCrossing_eq_neg_one_iff (hT : T ∈ G.spanningTrees) (h : s(x, y) ∈ T) (a z : V) :
    pathCrossing T a z x y = -1 ↔
      (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a y ∧
        (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x z := by
  have hex := not_and_of_mem_spanningTrees hT h a z
  rw [pathCrossing_of_mem h]
  split_ifs <;> simp_all

open Classical in
/-- **The crossing by the side of one endpoint.** On a spanning tree `T`, the signed crossing of
`(x, y)` by the path from `a` to `z` is the difference of the indicators that `a` and that `z` lie
on the side of `x` once `s(x, y)` is deleted. If `s(x, y) ∉ T`, both indicators are `1`. -/
theorem pathCrossing_eq_ite_sub_ite (hT : T ∈ G.spanningTrees) (a z x y : V) :
    pathCrossing T a z x y =
      (if (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a x
        then 1 else 0) -
      (if (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable z x
        then 1 else 0) := by
  by_cases h : s(x, y) ∈ T
  · -- Each of `a` and `z` lies on exactly one side of `s(x, y)`.
    have key := reachable_erase_iff_not_reachable_erase hT h
    rw [pathCrossing_of_mem h, reachable_comm (u := y), reachable_comm (u := x), key a, key z]
    split_ifs <;> simp_all
  · have hconn := (mem_spanningTrees.1 hT).2.connected
    rw [pathCrossing_of_notMem h, erase_eq_of_notMem h, ite_eq_left (hconn a x),
      ite_eq_left (hconn z x), sub_self]

/-- On a spanning tree, the path from `a` to `z` does not cross `(x, y)` exactly when deleting
`s(x, y)` leaves `a` and `z` joined. If `s(x, y) ∉ T`, both sides hold. -/
theorem pathCrossing_eq_zero_iff (hT : T ∈ G.spanningTrees) (a z x y : V) :
    pathCrossing T a z x y = 0 ↔
      (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a z := by
  by_cases h : s(x, y) ∈ T
  · have key := reachable_erase_iff_not_reachable_erase hT h
    rw [pathCrossing_eq_ite_sub_ite hT, sub_eq_zero]
    split_ifs with hax hzx hzx
    · exact iff_of_true rfl (hax.trans hzx.symm)
    · exact iff_of_false one_ne_zero fun haz => hzx (haz.symm.trans hax)
    · exact iff_of_false zero_ne_one fun haz => hax (haz.trans hzx)
    · -- Neither `a` nor `z` is on the side of `x`, so both are on the side of `y`.
      exact iff_of_true rfl
        ((not_not.1 (mt (key a).2 hax)).trans (not_not.1 (mt (key z).2 hzx)).symm)
  · rw [pathCrossing_of_notMem h, erase_eq_of_notMem h]
    exact iff_of_true rfl ((mem_spanningTrees.1 hT).2.connected a z)

/-- **Concatenating paths.** On a spanning tree, the signed crossings of a pair by the paths from
`a` to `b` and from `b` to `z` add up to its signed crossing by the path from `a` to `z`: a part of
the tree that both paths use is run through in opposite directions, and cancels. -/
theorem pathCrossing_add_pathCrossing (hT : T ∈ G.spanningTrees) (a b z x y : V) :
    pathCrossing T a b x y + pathCrossing T b z x y = pathCrossing T a z x y := by
  simp only [pathCrossing_eq_ite_sub_ite hT, sub_add_sub_cancel]

/-- The path between the endpoints of an edge `s(a, z)` of a spanning tree is that edge: it crosses
`(a, z)` once, `(z, a)` minus once, and no other pair. -/
theorem pathCrossing_of_mk_mem (hT : T ∈ G.spanningTrees) (h : s(a, z) ∈ T) (x y : V) :
    pathCrossing T a z x y =
      (if (a, z) = (x, y) then 1 else 0) - (if (a, z) = (y, x) then 1 else 0) := by
  have hne : a ≠ z := (adj_of_mk_mem_spanningTrees hT h).ne
  by_cases he : s(a, z) = s(x, y)
  · have hone : pathCrossing T a z a z = 1 := (pathCrossing_eq_one_iff hT h a z).2 ⟨.rfl, .rfl⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hone, hne]
    · simp [pathCrossing_swap_right T a z a z, hone, hne]
  · -- Any other edge survives the deletion of `s(x, y)`, and keeps `a` and `z` joined.
    have hadj : (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Adj a z :=
      (fromEdgeSet_adj _).2 ⟨mem_coe.2 (mem_erase.2 ⟨he, h⟩), hne⟩
    rw [Sym2.eq_iff, not_or] at he
    simp only [(pathCrossing_eq_zero_iff hT a z x y).2 hadj.reachable, Prod.mk.injEq, he,
      ite_false, sub_self]

/-- **The signed crossing counts the steps of a walk.** On a spanning tree `T`, the signed crossing
of `(x, y)` by the path from `a` to `z` is the number of steps from `x` to `y` minus the number of
steps from `y` to `x` of any walk of `T` from `a` to `z`. -/
theorem pathCrossing_eq_count_sub_count (hT : T ∈ G.spanningTrees)
    (p : (fromEdgeSet (T : Set (Sym2 V))).Walk a z) (x y : V) :
    pathCrossing T a z x y =
      ((p.darts.map Dart.toProd).count (x, y) : ℤ) - (p.darts.map Dart.toProd).count (y, x) := by
  induction p with
  | nil => simp
  | @cons a b z h p ih =>
    rw [← pathCrossing_add_pathCrossing hT a b z, ih,
      pathCrossing_of_mk_mem hT ((fromEdgeSet_adj _).1 h).1, Walk.darts_cons, List.map_cons,
      List.count_cons, List.count_cons]
    simp only [beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [add_comm, ← add_sub_add_comm]

/-- On a spanning tree `T`, the signed crossing of `(x, y)` by the path `p` of `T` from `a` to `z`
is `1` exactly when `p` steps from `x` to `y`. By `SimpleGraph.pathCrossing_swap_right`, it is `-1`
exactly when `p` steps from `y` to `x`. -/
theorem Walk.IsPath.pathCrossing_eq_one_iff_mem {p : (fromEdgeSet (T : Set (Sym2 V))).Walk a z}
    (hp : p.IsPath) (hT : T ∈ G.spanningTrees) (x y : V) :
    pathCrossing T a z x y = 1 ↔ (x, y) ∈ p.darts.map Dart.toProd := by
  -- A path runs through each edge at most once, so it cannot use both orientations of `s(x, y)`.
  have hnodup : (p.darts.map Dart.edge).Nodup := hp.isTrail.edges_nodup
  rw [pathCrossing_eq_count_sub_count hT p]
  constructor
  · intro h
    exact List.count_pos_iff.1 (by omega)
  · intro h
    have hyx : (y, x) ∉ p.darts.map Dart.toProd := fun h' => by
      obtain ⟨d, hd, hxy⟩ := List.mem_map.1 h
      obtain ⟨d', hd', hyx⟩ := List.mem_map.1 h'
      have hsymm : d' = d.symm := Dart.ext _ _ <| by
        rw [hyx, Dart.symm_toProd, hxy, Prod.swap_prod_mk]
      exact d.symm_ne (hsymm ▸ List.inj_on_of_nodup_map hnodup hd' hd
        ((dart_edge_eq_iff _ _).2 (.inr hsymm)))
    rw [List.count_eq_one_of_mem (hnodup.of_map.map Dart.toProd_injective) h,
      List.count_eq_zero_of_not_mem hyx]
    simp

open Classical in
/-- A multiple of the signed crossing, split into its two signs. -/
private theorem mul_pathCrossing_eq_ite_sub_ite {K : Type*} [CommRing K] (c : K)
    (T : Finset (Sym2 V)) (a z x y : V) :
    c * (pathCrossing T a z x y : K) =
      (if s(x, y) ∈ T ∧
          (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a x ∧
          (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable y z
        then c else 0) -
      (if s(x, y) ∈ T ∧
          (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a y ∧
          (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x z
        then c else 0) := by
  by_cases hs : s(x, y) ∈ T
  · rw [pathCrossing_of_mem hs]
    split_ifs <;> simp_all
  · simp [hs]

/-- **The tree side of Kirchhoff's current theorem.** For an edge `s(x, y)` of `G`, vertices `a`,
`z` and weights `w` in a commutative ring, the weighted sum over the spanning trees `T` of the
signed crossing of `(x, y)` by the path of `T` from `a` to `z` is `w s(x, y)` times the difference
between the weights of the forests rooted at `{a, z}` that join `x` to `a` and of those that join
`y` to `a`. For `a = z` both sides are `0`. -/
theorem sum_forestWeight_mul_pathCrossing {K : Type*} [CommRing K] (w : Sym2 V → K)
    (hxy : G.Adj x y) (a z : V)
    [DecidablePred fun F : Finset (Sym2 V) => (fromEdgeSet (F : Set (Sym2 V))).Reachable x a]
    [DecidablePred fun F : Finset (Sym2 V) => (fromEdgeSet (F : Set (Sym2 V))).Reachable y a] :
    ∑ T ∈ G.spanningTrees, forestWeight w T * pathCrossing T a z x y =
      w s(x, y) * (∑ F ∈ G.rootedForests {a, z} with
          (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x a, forestWeight w F -
        ∑ F ∈ G.rootedForests {a, z} with
          (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable y a,
          forestWeight w F) := by
  rcases eq_or_ne a z with rfl | h
  · -- Every forest rooted at `{a}` joins every vertex to `a`, so the two sums agree.
    have hall (v : V) : ∀ F ∈ G.rootedForests {a, a},
        (fromEdgeSet (F : Set (Sym2 V))).Reachable v a := fun F hF => by
      obtain ⟨r, ⟨hr, hvr⟩, -⟩ := (mem_rootedForests.1 hF).2.2 v
      rw [mem_insert, mem_singleton, or_self] at hr
      exact hr ▸ hvr
    rw [filter_true_of_mem (hall x), filter_true_of_mem (hall y), sub_self, mul_zero]
    exact sum_eq_zero fun T _ => by simp
  classical
  have hyx := G.sum_filter_spanningTrees_eq_mul_sum_filter_rootedForests w hxy.symm
    fun F => (fromEdgeSet (F : Set (Sym2 V))).Reachable a y ∧
      (fromEdgeSet (F : Set (Sym2 V))).Reachable x z
  rw [Sym2.eq_swap, filter_rootedForests_pair_reachable_and_reachable hxy.ne.symm h] at hyx
  -- Split the crossing into its two signs and delete `s(x, y)` from the trees.
  rw [sum_congr rfl fun T _ => mul_pathCrossing_eq_ite_sub_ite _ T a z x y, sum_sub_distrib,
    ← sum_filter, ← sum_filter, G.sum_filter_spanningTrees_eq_mul_sum_filter_rootedForests w hxy
      fun F => (fromEdgeSet (F : Set (Sym2 V))).Reachable a x ∧
        (fromEdgeSet (F : Set (Sym2 V))).Reachable y z,
    filter_rootedForests_pair_reachable_and_reachable hxy.ne h, hyx, ← mul_sub]
  congr 1
  -- In a forest rooted at `{a, z}`, each of `x` and `y` is joined to exactly one root.
  simp only [sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun F hF => ?_
  have key := reachable_iff_not_reachable_of_mem_rootedForests_pair hF h
  simp only [reachable_comm (u := a) (v := x), reachable_comm (u := a) (v := y), key x, key y]
  by_cases hx : (fromEdgeSet (F : Set (Sym2 V))).Reachable x z <;>
    by_cases hy : (fromEdgeSet (F : Set (Sym2 V))).Reachable y z <;> simp [hx, hy]

end PathCrossing

/-- A tree is its own only spanning tree. -/
theorem IsTree.spanningTrees_eq (hG : G.IsTree) : G.spanningTrees = {G.edgeFinset} := by
  -- A connected graph with finitely many edges has finitely many vertices.
  have : Finite V := hG.connected.preconnected.finite_edgeSet_iff_finite.1 G.edgeSet.toFinite
  have := Fintype.ofFinite V
  ext T
  rw [mem_singleton]
  refine ⟨fun hT => ?_, fun hT => hT ▸ hG.edgeFinset_mem_spanningTrees le_rfl⟩
  have hcard := card_add_one_of_mem_spanningTrees hT
  rw [← hG.card_edgeFinset, add_left_inj] at hcard
  exact eq_of_subset_of_card_le (mem_spanningTrees.1 hT).1 hcard.ge

/-- A tree has exactly one spanning tree. -/
theorem IsTree.numSpanningTrees_eq_one (hG : G.IsTree) : G.numSpanningTrees = 1 := by
  rw [numSpanningTrees_def, hG.spanningTrees_eq, card_singleton]

/-- Adding edges keeps every spanning tree a spanning tree. -/
theorem spanningTrees_mono {H : SimpleGraph V} [Fintype H.edgeSet] (h : G ≤ H) :
    G.spanningTrees ⊆ H.spanningTrees := fun _ hT => by
  rw [mem_spanningTrees] at hT ⊢
  exact ⟨hT.1.trans (edgeFinset_subset_edgeFinset.2 h), hT.2⟩

/-- **Monotonicity.** Adding edges does not decrease the number of spanning trees. -/
theorem numSpanningTrees_mono {H : SimpleGraph V} [Fintype H.edgeSet] (h : G ≤ H) :
    G.numSpanningTrees ≤ H.numSpanningTrees :=
  card_le_card (spanningTrees_mono h)

section Iso

variable {W : Type*} {H : SimpleGraph W} [Fintype H.edgeSet]

/-- An isomorphism sends the spanning trees of `G` to spanning trees of `H`. -/
theorem Iso.map_mem_spanningTrees (e : G ≃g H) {T : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTrees) : T.map e.toEquiv.toEmbedding.sym2Map ∈ H.spanningTrees := by
  rw [mem_spanningTrees] at hT ⊢
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    exact mem_edgeFinset.2 (e.map_mem_edgeSet_iff.2 (mem_edgeFinset.1 (hT.1 hy)))
  · -- `e` restricts to an isomorphism of the two spanning subgraphs.
    let e' : fromEdgeSet (T : Set (Sym2 V)) ≃g
        fromEdgeSet ((T.map e.toEquiv.toEmbedding.sym2Map : Finset (Sym2 W)) : Set (Sym2 W)) :=
      { e.toEquiv with
        map_rel_iff' := fun {a b} => by
          rw [fromEdgeSet_adj, fromEdgeSet_adj, mem_coe, mem_coe, ← Sym2.map_mk,
            ← mem_map' e.toEquiv.toEmbedding.sym2Map]
          simp }
    exact e'.isTree_iff.1 hT.2

private theorem Iso.numSpanningTrees_le (e : G ≃g H) :
    G.numSpanningTrees ≤ H.numSpanningTrees :=
  card_le_card_of_injOn _ (fun _ hT => e.map_mem_spanningTrees hT)
    (Finset.map_injective _).injOn

/-- **Invariance.** Isomorphic graphs have the same number of spanning trees. -/
theorem Iso.numSpanningTrees_eq (e : G ≃g H) : G.numSpanningTrees = H.numSpanningTrees :=
  (e.numSpanningTrees_le).antisymm e.symm.numSpanningTrees_le

end Iso

end SimpleGraph
