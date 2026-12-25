/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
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

The forests rooted at a single vertex are the spanning trees; on a nonempty vertex type no forest
is rooted at the empty set, and the only forest rooted at the whole vertex set is the empty one. On
`n` vertices a forest rooted at `R` has `n - #R` edges, and conversely a set of `n - #R` edges in
which every vertex is joined to some vertex of `R` is a forest rooted at `R`. A graph has a
spanning tree exactly when it is connected, every spanning tree of a graph on `n` vertices has
`n - 1` edges, a tree is its own only spanning tree, and the number of spanning trees
is invariant under isomorphism and monotone under adding edges. Deleting an edge `s(a, z)` is a
bijection from the spanning trees through it onto the forests rooted at `{a, z}`, with inverse
adding the edge; this is how spanning trees through an edge are counted and weighted.

The same bijection keeps track of sides. The signed crossing `pathCrossing T a z x y` of a pair
`(x, y)` by the path from `a` to `z` in an edge set `T` is read off from the two sides of `s(x, y)`
in `T`: `1` if deleting `s(x, y)` leaves `a` with `x` and `y` with `z`, `-1` if it leaves `a` with
`y` and `x` with `z`. For `a ≠ z`, a forest rooted at `{a, z}` that joins `x` to `a` and `y` to `z`
is rooted at `{x, y}` as well, so deleting `s(x, y)` matches the spanning trees crossed from `x` to
`y` with these forests. Summing, the weighted sum over the spanning trees of the crossings is
`w s(x, y)` times the difference between the weight of the forests rooted at `{a, z}` that join `x`
to `a` and the weight of those that join `y` to `a`; this is the combinatorial side of Kirchhoff's
theorem that the unit current from `a` to `z` is the expected crossing of the path of a weighted
random spanning tree.

## Main definitions

* `SimpleGraph.spanningTrees`: the spanning trees of `G`, as edge sets.
* `SimpleGraph.numSpanningTrees`: the number of spanning trees of `G`.
* `SimpleGraph.rootedForests`: the spanning forests of `G` rooted at a set of vertices.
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
* `SimpleGraph.numSpanningTrees_pos_iff`: a graph has a spanning tree if and only if it is
  connected.
* `SimpleGraph.card_add_one_of_mem_spanningTrees`: a spanning tree of a graph on `n` vertices has
  `n - 1` edges.
* `SimpleGraph.erase_mem_rootedForests_pair`, `SimpleGraph.insert_mem_spanningTrees`: deleting
  an edge `s(a, z)` from a spanning tree gives a forest rooted at `{a, z}`, and adding it back gives
  a spanning tree.
* `SimpleGraph.sum_filter_spanningTrees_eq_mul_sum_filter_rootedForests`,
  `SimpleGraph.sum_filter_spanningTrees_eq_mul_sum_rootedForests`: the weight of the spanning trees
  through an edge `s(a, z)` is `w s(a, z)` times the weight of the forests rooted at `{a, z}`, also
  when both are restricted by a property of the forest left by deleting `s(a, z)`.
* `SimpleGraph.reachable_iff_not_reachable_of_mem_rootedForests_pair`: in a forest rooted at two
  distinct vertices, every vertex is joined to exactly one of them.
* `SimpleGraph.mem_rootedForests_pair_of_reachable_of_reachable`: for `a ≠ z`, a forest rooted at
  `{a, z}` is rooted at any pair `{x, y}` with `x` in the tree of `a` and `y` in that of `z`.
* `SimpleGraph.pathCrossing_eq_one_iff`, `SimpleGraph.pathCrossing_eq_neg_one_iff`,
  `SimpleGraph.pathCrossing_eq_zero_iff`: on a spanning tree through `s(x, y)`, the crossing is
  `1` or `-1` according to the sides of `a` and `z`, and on any spanning tree it is `0` exactly
  when deleting `s(x, y)` leaves `a` and `z` joined.
* `SimpleGraph.sum_prod_mul_pathCrossing`: the weighted sum over the spanning trees of the signed
  crossings of an edge, as a difference of weights of forests rooted at `{a, z}`.
* `SimpleGraph.IsTree.numSpanningTrees_eq_one`: a tree has exactly one spanning tree.
* `SimpleGraph.Iso.numSpanningTrees_eq`, `SimpleGraph.numSpanningTrees_mono`: the number of
  spanning trees is an isomorphism invariant, and it does not decrease when edges are added.

## References

* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer, 2014, Chapter 4.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Exercise 4.23, for Kirchhoff's current theorem.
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

/-- A spanning tree of a graph on `n` vertices has `n - 1` edges. -/
theorem card_add_one_of_mem_spanningTrees [Fintype V] {T : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTrees) : #T + 1 = Fintype.card V := by
  rw [mem_spanningTrees] at hT
  have h := (isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.1 hT.2).2
  rwa [edgeSet_fromEdgeSet_of_subset fun e he => mem_edgeFinset.1 (hT.1 he), Set.ncard_coe_finset,
    Nat.card_eq_fintype_card] at h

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
    ∑ T ∈ G.spanningTrees with s(a, z) ∈ T ∧ p (T.erase s(a, z)), ∏ e ∈ T, w e =
      w s(a, z) * ∑ F ∈ G.rootedForests {a, z} with p F, ∏ e ∈ F, w e := by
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
  · exact (mul_prod_erase _ w (mem_filter.1 hT).2.1).symm

/-- **Spanning trees through an edge.** For an edge `s(a, z)` of `G` and weights `w` in a
commutative semiring, the total weight of the spanning trees containing `s(a, z)` is `w s(a, z)`
times the total weight of the forests rooted at `{a, z}`: deleting `s(a, z)` is a bijection
between the two. -/
theorem sum_filter_spanningTrees_eq_mul_sum_rootedForests {K : Type*} [CommSemiring K]
    (w : Sym2 V → K) (h : G.Adj a z) :
    ∑ T ∈ G.spanningTrees with s(a, z) ∈ T, ∏ e ∈ T, w e =
      w s(a, z) * ∑ F ∈ G.rootedForests {a, z}, ∏ e ∈ F, w e := by
  simpa using G.sum_filter_spanningTrees_eq_mul_sum_filter_rootedForests w h fun _ => True

end EdgeDeletion

section PathCrossing

variable [DecidableEq V] {T : Finset (Sym2 V)} {a z x y : V}

/-- In a forest rooted at `{a, z}` with `a ≠ z`, a vertex is joined to `a` exactly when it is not
joined to `z`. -/
theorem reachable_iff_not_reachable_of_mem_rootedForests_pair {F : Finset (Sym2 V)}
    (hF : F ∈ G.rootedForests {a, z}) (h : a ≠ z) (v : V) :
    (fromEdgeSet (F : Set (Sym2 V))).Reachable v a ↔
      ¬(fromEdgeSet (F : Set (Sym2 V))).Reachable v z := by
  obtain ⟨r, ⟨hr, hvr⟩, hu⟩ := (mem_rootedForests.1 hF).2.2 v
  refine ⟨fun hva hvz => h ((hu a ⟨by simp, hva⟩).trans (hu z ⟨by simp, hvz⟩).symm),
    fun hvz => ?_⟩
  rcases mem_insert.1 hr with rfl | hr
  · exact hvr
  · exact absurd (mem_singleton.1 hr ▸ hvr) hvz

/-- **Moving both roots within their trees.** A forest rooted at `{a, z}`, with `a ≠ z`, is also
rooted at `{x, y}` whenever it joins `x` to `a` and `y` to `z`. -/
theorem mem_rootedForests_pair_of_reachable_of_reachable {F : Finset (Sym2 V)}
    (hF : F ∈ G.rootedForests {a, z}) (h : a ≠ z)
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

/-- On a spanning tree, the path from `a` to `z` does not cross `(x, y)` exactly when deleting
`s(x, y)` leaves `a` and `z` joined. If `s(x, y) ∉ T`, both sides hold. -/
theorem pathCrossing_eq_zero_iff (hT : T ∈ G.spanningTrees) (a z x y : V) :
    pathCrossing T a z x y = 0 ↔
      (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a z := by
  by_cases h : s(x, y) ∈ T
  · rw [pathCrossing_of_mem h]
    -- Each of `a` and `z` lies on exactly one side of `s(x, y)`; split on these sides.
    have key := reachable_iff_not_reachable_of_mem_rootedForests_pair
      (erase_mem_rootedForests_pair hT h)
      (G.mem_edgeSet.1 (mem_edgeFinset.1 ((mem_spanningTrees.1 hT).1 h))).ne
    by_cases hax : (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a x
      <;> by_cases hzx :
        (fromEdgeSet ((T.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable z x
    · rw [ite_eq_right fun h => (key z).1 hzx h.2.symm, ite_eq_right fun h => (key a).1 hax h.1,
        sub_self]
      exact iff_of_true rfl (hax.trans hzx.symm)
    · rw [ite_eq_left ⟨hax, (not_not.1 (mt (key z).2 hzx)).symm⟩,
        ite_eq_right fun h => (key a).1 hax h.1, sub_zero]
      exact iff_of_false one_ne_zero fun haz => hzx (haz.symm.trans hax)
    · rw [ite_eq_right fun h => hax h.1, ite_eq_left ⟨not_not.1 (mt (key a).2 hax), hzx.symm⟩,
        zero_sub]
      exact iff_of_false (neg_ne_zero.2 one_ne_zero) fun haz => hax (haz.trans hzx)
    · rw [ite_eq_right fun h => hax h.1, ite_eq_right fun h => hzx h.2.symm, sub_self]
      exact iff_of_true rfl
        ((not_not.1 (mt (key a).2 hax)).trans (not_not.1 (mt (key z).2 hzx)).symm)
  · rw [pathCrossing_of_notMem h, erase_eq_of_notMem h]
    exact iff_of_true rfl ((mem_spanningTrees.1 hT).2.connected a z)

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
theorem sum_prod_mul_pathCrossing {K : Type*} [CommRing K] (w : Sym2 V → K) (hxy : G.Adj x y)
    (a z : V)
    [DecidablePred fun F : Finset (Sym2 V) => (fromEdgeSet (F : Set (Sym2 V))).Reachable x a]
    [DecidablePred fun F : Finset (Sym2 V) => (fromEdgeSet (F : Set (Sym2 V))).Reachable y a] :
    ∑ T ∈ G.spanningTrees, (∏ e ∈ T, w e) * pathCrossing T a z x y =
      w s(x, y) * (∑ F ∈ G.rootedForests {a, z} with
          (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x a, ∏ e ∈ F, w e -
        ∑ F ∈ G.rootedForests {a, z} with
          (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable y a, ∏ e ∈ F, w e) := by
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
