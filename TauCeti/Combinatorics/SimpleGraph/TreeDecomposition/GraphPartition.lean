/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Order.Partition.Basic
public import TauCeti.Combinatorics.SimpleGraph.StrongProduct
public import TauCeti.Combinatorics.SimpleGraph.TreeDecomposition.Treewidth
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Graph-partitions of bounded treewidth

A *graph-partition* of a graph `G` is a partition of its vertices into nonempty parts, together with
a graph `H` on the parts in which two distinct parts are adjacent whenever an edge of `G` joins
them. The graph `H` may have further edges. If `H` has treewidth at most `k` and every part has at
most `q` vertices, then `G` is a subgraph of a graph of treewidth at most `k` in which every vertex
is replaced by a clique of `q` vertices. In particular `G` has a tree decomposition whose bags have
at most `(k + 1) * q` vertices.

Such partitions are built piece by piece. To glue two of them, the parts that they share must form a
clique of the graph on the parts, so this file works with partitions that are *rooted* at a set `R`
of pairwise adjacent parts. The pieces are subgraphs of `G` induced on sets `s` of vertices. Their
parts are kept as subsets of the vertex type of `G`, so that partitions of different pieces can have
parts in common.

## Main definitions

* `SimpleGraph.IsGraphPartition G P H`: the partition `P` of a set `s` of vertices of `G` and the
  graph `H` on its parts form a graph-partition of the subgraph of `G` induced on `s`.
* `SimpleGraph.IsRootedPartition G k q P H R`: moreover the parts have at most `q` vertices, `H` has
  treewidth at most `k`, and the members of `R` are parts that are pairwise adjacent in `H`. For
  `R = ∅` this is a `(k, q)`-partition in the sense of Joret, Lochet and Seweryn.
* `SimpleGraph.HasRootedPartition G k q s R`: the subgraph of `G` induced on `s` has such a
  partition.

## Main results

* `SimpleGraph.HasRootedPartition.hasTreewidthLE_induce`: the resulting bound on the treewidth.
* `SimpleGraph.isRootedPartition_top`: at most `k + 1` parts, pairwise adjacent.
* `SimpleGraph.IsRootedPartition.exists_union`: gluing two partitions along common roots. The parts
  and the graph on them are the unions of the given ones.
* `SimpleGraph.IsRootedPartition.exists_insert`: adding a part that is joined only to the roots. The
  other parts and the graph on them do not change.
* `SimpleGraph.hasRootedPartition_sUnion`, `SimpleGraph.HasRootedPartition.union` and
  `SimpleGraph.HasRootedPartition.insert`: the same for the existence of rooted partitions.
* `SimpleGraph.IsGraphPartition.isContained_strongProd_top`: if the parts of a graph-partition have
  at most `q` vertices, then the partitioned graph is isomorphic to a subgraph of `H ⊠ K_q`, where
  `H` is the given graph on the parts.
* `SimpleGraph.hasRootedPartition_univ_empty_iff`: a graph has a `(k, q)`-partition exactly when it
  is isomorphic to a subgraph of `H ⊠ K_q` for some graph `H` of treewidth at most `k`.

## References

* G. Joret, W. Lochet and M. T. Seweryn, *Edge separators for graphs excluding a minor*,
  Electron. J. Combin. 30 (2023), no. 4, Paper 4.12, <https://doi.org/10.37236/11744>, §2.
-/

public section

open Set

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {s t X : Set V} {R R' : Set (Set V)} {k l q q' : ℕ}

/-- A partition `P` of a set `s` of vertices of `G` and a graph `H` on the parts of `P` form a
**graph-partition** of the subgraph of `G` induced on `s` when two distinct parts are adjacent in
`H` whenever an edge of `G` joins them. Parts are nonempty, and `H` may have further edges. -/
def IsGraphPartition (G : SimpleGraph V) (P : _root_.Partition s) (H : SimpleGraph P) : Prop :=
  ∀ ⦃X Y : P⦄, X ≠ Y → ∀ ⦃x⦄, x ∈ (X : Set V) → ∀ ⦃y⦄, y ∈ (Y : Set V) → G.Adj x y → H.Adj X Y

theorem isGraphPartition_iff {P : _root_.Partition s} {H : SimpleGraph P} :
    G.IsGraphPartition P H ↔ ∀ ⦃X Y : P⦄, X ≠ Y →
      ∀ ⦃x⦄, x ∈ (X : Set V) → ∀ ⦃y⦄, y ∈ (Y : Set V) → G.Adj x y → H.Adj X Y := Iff.rfl

/-- The partition `P` of `s` and the graph `H` on its parts form a graph-partition of the subgraph
of `G` induced on `s`, with parts of at most `q` vertices and `H` of treewidth at most `k`, that is
**rooted** at `R`: the members of `R` are parts, and they are pairwise adjacent in `H`. -/
@[mk_iff]
structure IsRootedPartition (G : SimpleGraph V) (k q : ℕ) (P : _root_.Partition s)
    (H : SimpleGraph P) (R : Set (Set V)) : Prop where
  /-- Distinct parts that are joined by an edge of `G` are adjacent in `H`. -/
  isGraphPartition : G.IsGraphPartition P H
  /-- Every part has at most `q` vertices. -/
  encard_le : ∀ X ∈ P, X.encard ≤ q
  /-- The graph on the parts has treewidth at most `k`. -/
  hasTreewidthLE : H.HasTreewidthLE k
  /-- The roots are parts. -/
  subset : R ⊆ P
  /-- The roots are pairwise adjacent. -/
  isClique : H.IsClique (Subtype.val ⁻¹' R)

/-- The subgraph of `G` induced on `s` has a graph-partition into parts of at most `q` vertices,
with a graph of treewidth at most `k` on the parts, that is rooted at `R`: see
`SimpleGraph.IsRootedPartition`.

A bound `p` on the sizes of the parts that is not a natural number can be replaced by `⌊p⌋₊`
(`SimpleGraph.hasRootedPartition_floor_iff`). -/
def HasRootedPartition (G : SimpleGraph V) (k q : ℕ) (s : Set V) (R : Set (Set V)) : Prop :=
  ∃ (P : _root_.Partition s) (H : SimpleGraph P), G.IsRootedPartition k q P H R

theorem hasRootedPartition_iff : G.HasRootedPartition k q s R ↔
    ∃ (P : _root_.Partition s) (H : SimpleGraph P), G.IsRootedPartition k q P H R :=
  Iff.rfl

theorem IsRootedPartition.hasRootedPartition {P : _root_.Partition s} {H : SimpleGraph P}
    (h : G.IsRootedPartition k q P H R) : G.HasRootedPartition k q s R :=
  ⟨P, H, h⟩

/-- A rooted partition stays one, with the same parts and the same graph on them, when roots are
dropped and the bounds are raised. -/
theorem IsRootedPartition.mono {P : _root_.Partition s} {H : SimpleGraph P}
    (h : G.IsRootedPartition k q P H R) (hkl : k ≤ l) (hq : q ≤ q') (hR : R' ⊆ R) :
    G.IsRootedPartition l q' P H R' where
  isGraphPartition := h.isGraphPartition
  encard_le X hX := (h.encard_le X hX).trans (mod_cast hq)
  hasTreewidthLE := h.hasTreewidthLE.mono hkl
  subset := hR.trans h.subset
  isClique := h.isClique.subset (preimage_mono hR)

/-- The parts of a rooted partition may be bounded by an element `p` of an ordered semiring, such as
a real number, in place of a natural number. -/
theorem hasRootedPartition_floor_iff {α : Type*} [Semiring α] [LinearOrder α]
    [FloorSemiring α] {p : α} : G.HasRootedPartition k ⌊p⌋₊ s R ↔
    ∃ (P : _root_.Partition s) (H : SimpleGraph P), G.IsGraphPartition P H ∧
      (∀ X ∈ P, X.Finite ∧ (X.ncard : α) ≤ p) ∧ H.HasTreewidthLE k ∧ R ⊆ P ∧
      H.IsClique (Subtype.val ⁻¹' R) := by
  have key {P : _root_.Partition s} {X : Set V} (hX : X ∈ P) :
      X.encard ≤ ⌊p⌋₊ ↔ X.Finite ∧ (X.ncard : α) ≤ p := by
    rw [encard_le_coe_iff_finite_ncard_le]
    refine and_congr_right fun hfin ↦ Nat.le_floor_iff' ?_
    exact (ncard_pos hfin).2 (P.nonempty_of_mem hX) |>.ne'
  simp_rw [hasRootedPartition_iff, isRootedPartition_iff]
  exact exists₂_congr fun P H ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₂_congr fun X hX ↦ key hX

namespace HasRootedPartition

/-- The roots may be dropped, and the bounds may be raised. -/
theorem mono (h : G.HasRootedPartition k q s R) (hkl : k ≤ l) (hq : q ≤ q') (hR : R' ⊆ R) :
    G.HasRootedPartition l q' s R' := by
  obtain ⟨P, H, hP⟩ := h
  exact (hP.mono hkl hq hR).hasRootedPartition

theorem nonempty_of_mem (h : G.HasRootedPartition k q s R) (hX : X ∈ R) : X.Nonempty := by
  obtain ⟨P, -, -, -, -, hRP, -⟩ := h
  exact P.nonempty_of_mem (hRP hX)

theorem subset_of_mem (h : G.HasRootedPartition k q s R) (hX : X ∈ R) : X ⊆ s := by
  obtain ⟨P, -, -, -, -, hRP, -⟩ := h
  exact P.subset_of_mem (hRP hX)

theorem encard_le_of_mem (h : G.HasRootedPartition k q s R) (hX : X ∈ R) : X.encard ≤ q := by
  obtain ⟨P, -, -, hP, -, hRP, -⟩ := h
  exact hP X (hRP hX)

theorem pairwiseDisjoint (h : G.HasRootedPartition k q s R) : R.PairwiseDisjoint id := by
  obtain ⟨P, -, -, -, -, hRP, -⟩ := h
  exact P.pairwiseDisjoint.subset hRP

end HasRootedPartition

/-! ### Constructions

To combine graphs on the parts of different partitions, we regard them as graphs on all sets of
vertices, by `SimpleGraph.spanningCoe`. -/

/-- At most `k + 1` parts of at most `q` vertices form a rooted partition with the complete graph on
the parts, and all of them are roots. -/
theorem isRootedPartition_top {P : _root_.Partition s} (hcard : (P : Set (Set V)).encard ≤ k + 1)
    (hq : ∀ X ∈ P, X.encard ≤ q) : G.IsRootedPartition k q P ⊤ P := by
  have hfin : (P : Set (Set V)).Finite := finite_of_encard_le_coe (k := k + 1) (mod_cast hcard)
  have : Finite P := hfin.to_subtype
  refine ⟨fun _ _ h _ _ _ _ _ ↦ h, hq, hasTreewidthLE_of_card_le _ ?_, subset_rfl, .top _⟩
  rw [← hfin.cast_ncard_eq] at hcard
  exact (Nat.card_coe_set_eq (P : Set (Set V))).trans_le (mod_cast hcard)

/-- At most `k + 1` disjoint nonempty sets of at most `q` vertices are the parts of a rooted
partition of their union, and all of them are roots.

`SimpleGraph.isRootedPartition_top` describes the graph on the parts. -/
theorem hasRootedPartition_sUnion (hR : R.PairwiseDisjoint id) (hne : ∀ X ∈ R, X.Nonempty)
    (hcard : R.encard ≤ k + 1) (hq : ∀ X ∈ R, X.encard ≤ q) :
    G.HasRootedPartition k q (⋃₀ R) R :=
  (isRootedPartition_top (P := ⟨R, hR.sSupIndep, fun h ↦ (hne _ h).ne_empty rfl, rfl⟩)
    hcard hq).hasRootedPartition

namespace IsRootedPartition

variable {P : _root_.Partition s} {Q : _root_.Partition t} {H : SimpleGraph P} {L : SimpleGraph Q}

private theorem adj_spanningCoe (h : G.IsRootedPartition k q P H R) {X Y : Set V} (hX : X ∈ P)
    (hY : Y ∈ P) (hXY : X ≠ Y) {x y : V} (hx : x ∈ X) (hy : y ∈ Y) (hxy : G.Adj x y) :
    (spanningCoe (s := P) H).Adj X Y :=
  (Embedding.spanningCoe (s := P) H).map_adj_iff (v := ⟨X, hX⟩) (w := ⟨Y, hY⟩) |>.2 <|
    h.isGraphPartition (by simpa using hXY) hx hy hxy

private theorem isClique_spanningCoe (h : G.IsRootedPartition k q P H R) :
    (spanningCoe (s := P) H).IsClique R := fun X hX Y hY hXY ↦
  (Embedding.spanningCoe (s := P) H).map_adj_iff (v := ⟨X, h.subset hX⟩)
    (w := ⟨Y, h.subset hY⟩) |>.2 <| h.isClique hX hY (by simpa using hXY)

/-- **Gluing rooted partitions.** Let `s` and `t` be sets of vertices whose common vertices all lie
in members of `R`, such that no edge joins `s \ t` to `t \ s`. Let `P` and `H` form a partition of
the subgraph induced on `s` that is rooted at `R`, and let `Q` and `L` form one of the subgraph
induced on `t` that is rooted at a set `R'` containing `R`. Then the parts of `P` and `Q`, with the
union of the graphs `H` and `L`, form a partition of the subgraph induced on `s ∪ t` that is rooted
at `R'`. -/
theorem exists_union (hs : G.IsRootedPartition k q P H R) (ht : G.IsRootedPartition k q Q L R')
    (hR : R ⊆ R') (hst : s ∩ t ⊆ ⋃₀ R)
    (hG : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ t → G.Adj u v → u ∈ t ∨ v ∈ s) :
    ∃ PQ : _root_.Partition (s ∪ t), (PQ : Set (Set V)) = (P : Set (Set V)) ∪ Q ∧
      G.IsRootedPartition k q PQ
        (induce (PQ : Set (Set V)) (spanningCoe (s := P) H ⊔ spanningCoe (s := Q) L)) R' := by
  -- A part of one partition that meets a part of the other is a root, so the two are equal.
  have meet {X Y : Set V} (hX : X ∈ P) (hY : Y ∈ Q) {x : V} (hxX : x ∈ X) (hxY : x ∈ Y) :
      X ∈ R ∧ X = Y := by
    obtain ⟨Z, hZ, hxZ⟩ := hst ⟨P.subset_of_mem hX hxX, Q.subset_of_mem hY hxY⟩
    obtain rfl := P.eq_of_mem_of_mem hX (hs.subset hZ) hxX hxZ
    exact ⟨hZ, Q.eq_of_mem_of_mem (ht.subset (hR hZ)) hY hxZ hxY⟩
  have hinter : (P ∩ Q : Set (Set V)) ⊆ R := fun X hX ↦
    have ⟨_, hx⟩ := P.nonempty_of_mem hX.1
    (meet hX.1 hX.2 hx hx).1
  let PQ : _root_.Partition (s ∪ t) :=
    { parts := P ∪ Q
      sSupIndep' := PairwiseDisjoint.sSupIndep <| pairwiseDisjoint_union.2
        ⟨P.pairwiseDisjoint, Q.pairwiseDisjoint, fun X hX Y hY hXY ↦
          Set.disjoint_left.2 fun _ hxX hxY ↦ hXY (meet hX hY hxX hxY).2⟩
      bot_notMem' := fun h ↦ h.elim P.bot_notMem Q.bot_notMem
      sSup_eq' := by rw [sSup_union, P.sSup_eq, Q.sSup_eq] }
  -- An edge of `G` between a part of `P` and a part of `Q` has both ends in `s` or both in `t`.
  have cross {X Y : Set V} (hX : X ∈ P) (hY : Y ∈ Q) (hXY : X ≠ Y) {x y : V} (hx : x ∈ X)
      (hy : y ∈ Y) (h : G.Adj x y) :
      (spanningCoe (s := P) H ⊔ spanningCoe (s := Q) L).Adj X Y := by
    obtain hxt | hys := hG (P.subset_of_mem hX hx) (Q.subset_of_mem hY hy) h
    · obtain ⟨Z, hZ, hxZ⟩ := Q.mem_iff_exists.1 hxt
      obtain rfl := (meet hX hZ hx hxZ).2
      exact .inr (ht.adj_spanningCoe hZ hY hXY hx hy h)
    · obtain ⟨Z, hZ, hyZ⟩ := P.mem_iff_exists.1 hys
      obtain rfl := (meet hZ hY hyZ hy).2
      exact .inl (hs.adj_spanningCoe hX hZ hXY hx hy h)
  refine ⟨PQ, rfl, ?_, fun X hX ↦ hX.elim (hs.encard_le X) (ht.encard_le X), ?_,
    ht.subset.trans subset_union_right, ?_⟩
  · rintro ⟨X, hX | hX⟩ ⟨Y, hY | hY⟩ hXY x hx y hy h
    all_goals replace hXY : X ≠ Y := Subtype.coe_ne_coe.2 hXY
    exacts [.inl (hs.adj_spanningCoe hX hY hXY hx hy h), cross hX hY hXY hx hy h,
      (cross hY hX hXY.symm hy hx h.symm).symm, .inr (ht.adj_spanningCoe hX hY hXY hx hy h)]
  · refine HasTreewidthLE.induce_sup (s := P) (t := Q) ?_ ?_ ?_ ?_
      (hs.isClique_spanningCoe.subset hinter)
      (ht.isClique_spanningCoe.subset (hinter.trans hR))
    · rw [induce_spanningCoe]
      exact hs.hasTreewidthLE
    · rw [induce_spanningCoe]
      exact ht.hasTreewidthLE
    · rw [support_spanningCoe]
      exact Subtype.coe_image_subset _ _
    · rw [support_spanningCoe]
      exact Subtype.coe_image_subset _ _
  · exact isClique_induce_iff.2
      ((ht.isClique_spanningCoe.mono le_sup_right).subset (image_preimage_subset _ _))

/-- **Adding a part to a rooted partition.** Let `X` be a nonempty set of at most `q` vertices
outside `s`, such that every edge between `X` and `s` ends in a member of `R`. Let `P` and `H` form
a partition of the subgraph induced on `s` that is rooted at `R`, where `R` has at most `k` members.
Then the parts of `P` together with `X`, with the edges of `H` and those joining `X` to the members
of `R`, form a partition of the subgraph induced on `X ∪ s` that is rooted at `R` and `X`. -/
theorem exists_insert (h : G.IsRootedPartition k q P H R) (hR : R.encard ≤ k) (hX : X.Nonempty)
    (hXq : X.encard ≤ q) (hXs : Disjoint X s)
    (hG : ∀ ⦃x⦄, x ∈ X → ∀ ⦃v⦄, v ∈ s → G.Adj x v → v ∈ ⋃₀ R) :
    ∃ PX : _root_.Partition (X ∪ s), (PX : Set (Set V)) = insert X (P : Set (Set V)) ∧
      G.IsRootedPartition k q PX
        (induce (PX : Set (Set V))
          (spanningCoe (s := P) H ⊔ (⊤ : SimpleGraph (Set V)).between {X} R))
        (insert X R) := by
  have hRs : ⋃₀ R ⊆ s := sUnion_subset fun Y hY ↦ P.subset_of_mem (h.subset hY)
  -- Glue with the complete graph on `X` and the roots.
  let Q : _root_.Partition (X ∪ ⋃₀ R) :=
    { parts := insert X R
      sSupIndep' := PairwiseDisjoint.sSupIndep <| (P.pairwiseDisjoint.subset h.subset).insert
        fun Y hY _ ↦ hXs.mono_right (P.subset_of_mem (h.subset hY))
      bot_notMem' := fun h0 ↦ h0.elim (fun h0 ↦ hX.ne_empty h0.symm)
        fun h0 ↦ P.bot_notMem (h.subset h0)
      sSup_eq' := sUnion_insert X R }
  have hQcoe : (Q : Set (Set V)) = insert X R := rfl
  have hQ : G.IsRootedPartition k q Q ⊤ (insert X R) := by
    rw [← hQcoe]
    refine isRootedPartition_top ?_ fun Y hY ↦ ?_
    · rw [hQcoe]
      exact (encard_insert_le R X).trans (by gcongr)
    · obtain rfl | hY := hQcoe.subset hY
      exacts [hXq, h.encard_le Y (h.subset hY)]
  have hgraph : spanningCoe (s := P) H ⊔ spanningCoe (s := Q) ⊤ =
      spanningCoe (s := P) H ⊔ (⊤ : SimpleGraph (Set V)).between {X} R := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le_sup_left ?_ _)
    · rintro _ _ ⟨-, ⟨Y, hY⟩, ⟨Z, hZ⟩, hYZ, rfl, rfl⟩
      obtain rfl | hYR := hQcoe.subset hY <;> obtain rfl | hZR := hQcoe.subset hZ
      exacts [(hYZ rfl).elim, .inr ⟨Subtype.coe_ne_coe.2 hYZ, .inl ⟨rfl, hZR⟩⟩,
        .inr ⟨Subtype.coe_ne_coe.2 hYZ, .inr ⟨hYR, rfl⟩⟩,
        .inl (h.isClique_spanningCoe hYR hZR (Subtype.coe_ne_coe.2 hYZ))]
    · rintro Y Z ⟨hYZ, hYZR⟩
      refine hQ.isClique_spanningCoe ?_ ?_ hYZ <;> grind
  have hunion : s ∪ (X ∪ ⋃₀ R) = X ∪ s := by
    rw [union_left_comm, union_eq_left.2 hRs]
  rw [← hunion, ← hgraph]
  have hinter : s ∩ (X ∪ ⋃₀ R) ⊆ ⋃₀ R := by
    rintro v ⟨hvs, hvX | hvR⟩
    exacts [(hXs.notMem_of_mem_left hvX hvs).elim, hvR]
  obtain ⟨PX, hPX, hPXG⟩ := h.exists_union hQ (subset_insert X R) hinter <| by
    rintro u hu v (hv | hv) huv
    exacts [.inl (.inr (hG hv hu huv.symm)), .inr (hRs hv)]
  refine ⟨PX, hPX.trans ?_, hPXG⟩
  rw [hQcoe, union_insert, union_eq_left.2 h.subset]

end IsRootedPartition

namespace HasRootedPartition

/-- **Gluing rooted partitions.** Let `s` and `t` be sets of vertices whose common vertices all lie
in members of `R`, such that no edge joins `s \ t` to `t \ s`. If the subgraphs induced on `s` and
on `t` have partitions rooted at `R`, so has the subgraph induced on `s ∪ t`. If the partition of
`t` is rooted at a larger set `R'`, then so is the partition of `s ∪ t`.

`SimpleGraph.IsRootedPartition.exists_union` describes the partition of `s ∪ t`. -/
theorem union (hs : G.HasRootedPartition k q s R) (ht : G.HasRootedPartition k q t R')
    (hR : R ⊆ R') (hst : s ∩ t ⊆ ⋃₀ R)
    (hG : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ t → G.Adj u v → u ∈ t ∨ v ∈ s) :
    G.HasRootedPartition k q (s ∪ t) R' := by
  obtain ⟨P, H, hP⟩ := hs
  obtain ⟨Q, L, hQ⟩ := ht
  obtain ⟨PQ, -, hPQ⟩ := hP.exists_union hQ hR hst hG
  exact hPQ.hasRootedPartition

/-- **Adding a part to a rooted partition.** Let `X` be a nonempty set of at most `q` vertices
outside `s`, such that every edge between `X` and `s` ends in a member of `R`. If `R` has at most
`k` members and the subgraph induced on `s` has a partition rooted at `R`, then the subgraph induced
on `X ∪ s` has a partition rooted at `R` and `X`.

`SimpleGraph.IsRootedPartition.exists_insert` describes the partition of `X ∪ s`. -/
protected theorem insert (h : G.HasRootedPartition k q s R) (hR : R.encard ≤ k) (hX : X.Nonempty)
    (hXq : X.encard ≤ q) (hXs : Disjoint X s)
    (hG : ∀ ⦃x⦄, x ∈ X → ∀ ⦃v⦄, v ∈ s → G.Adj x v → v ∈ ⋃₀ R) :
    G.HasRootedPartition k q (X ∪ s) (insert X R) := by
  obtain ⟨P, H, hP⟩ := h
  obtain ⟨PX, -, hPX⟩ := hP.exists_insert hR hX hXq hXs hG
  exact hPX.hasRootedPartition

end HasRootedPartition

/-! ### Strong products and treewidth -/

/-- If the subgraph of `G` induced on `s` is isomorphic to a subgraph of the strong product
`H ⊠ K_q`, where `H` has treewidth at most `k`, then it has a graph-partition into parts of at most
`q` vertices, with a graph of treewidth at most `k` on the parts. -/
theorem HasTreewidthLE.hasRootedPartition {H : SimpleGraph W} (hH : H.HasTreewidthLE k)
    (h : G.induce s ⊑ H ⊠ (⊤ : SimpleGraph (Fin q))) : G.HasRootedPartition k q s ∅ := by
  obtain ⟨f, hadj, hf⟩ := isContained_strongProd_top_iff.1 h
  have fibre {w : W} {x : V} : x ∈ Subtype.val '' (f ⁻¹' {w}) ↔ ∃ hx : x ∈ s, f ⟨x, hx⟩ = w := by
    simp
  let P : _root_.Partition s := .removeBot (range fun w ↦ Subtype.val '' (f ⁻¹' {w}))
    (PairwiseDisjoint.sSupIndep <| by
      rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ h
      refine Set.disjoint_left.2 fun x hx hx' ↦ h ?_
      obtain ⟨_, rfl⟩ := fibre.1 hx
      obtain ⟨_, rfl⟩ := fibre.1 hx'
      rfl) (by
      ext x
      simp [fibre])
  -- Every part is the fibre of a vertex of `H`.
  have hP (X : P) : ∃ w, (X : Set V) = Subtype.val '' (f ⁻¹' {w}) := by
    obtain ⟨⟨w, hw⟩, -⟩ := X.property
    exact ⟨w, hw.symm⟩
  choose g hg using hP
  have hgf {X : P} {x : V} (hx : x ∈ (X : Set V)) : ∃ hx : x ∈ s, f ⟨x, hx⟩ = g X :=
    fibre.1 (hg X ▸ hx)
  have hinj : Function.Injective g := fun X Y h ↦ Subtype.ext (by rw [hg, hg, h])
  refine ⟨P, H.comap g, fun X Y hXY x hx y hy h ↦ ?_, fun X hX ↦ ?_,
    hH.of_isContained ⟨(Embedding.comap ⟨g, hinj⟩ H).toCopy⟩, empty_subset _, by simp⟩
  · obtain ⟨hxs, hx⟩ := hgf hx
    obtain ⟨hys, hy⟩ := hgf hy
    have := hadj (u := ⟨x, hxs⟩) (v := ⟨y, hys⟩) h
    rw [hx, hy] at this
    exact this.resolve_left (hinj.ne hXY)
  · obtain ⟨⟨w, rfl⟩, -⟩ := hX
    exact (encard_image_le _ _).trans (by simpa using hf w)

/-- If `P` and `H` form a graph-partition of the subgraph of `G` induced on `s`, and the parts have
at most `q` vertices, then this subgraph is isomorphic to a subgraph of the strong product
`H ⊠ K_q`. -/
theorem IsGraphPartition.isContained_strongProd_top {P : _root_.Partition s} {H : SimpleGraph P}
    (h : G.IsGraphPartition P H) (hq : ∀ X ∈ P, X.encard ≤ q) :
    G.induce s ⊑ H ⊠ (⊤ : SimpleGraph (Fin q)) := by
  have hmem (v : s) : ∃ X : P, (v : V) ∈ (X : Set V) := by
    simpa using P.mem_iff_exists.1 v.property
  choose f hf using hmem
  refine isContained_strongProd_top_iff.2 ⟨f, fun u v huv ↦ ?_, fun X ↦ ?_⟩
  · exact or_iff_not_imp_left.2 fun hne ↦ h hne (hf u) (hf v) huv
  · rw [← Subtype.val_injective.encard_image]
    refine (encard_le_encard ?_).trans ((hq X X.property).trans (by simp))
    rintro _ ⟨v, rfl, rfl⟩
    exact hf v

/-- The subgraph of `G` induced on `s` has a graph-partition into parts of at most `q` vertices,
with a graph of treewidth at most `k` on the parts, exactly when it is isomorphic to a subgraph of
the strong product `H ⊠ K_q` for some graph `H` of treewidth at most `k`. -/
theorem hasRootedPartition_empty_iff : G.HasRootedPartition k q s ∅ ↔
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.HasTreewidthLE k ∧
      G.induce s ⊑ H ⊠ (⊤ : SimpleGraph (Fin q)) := by
  refine ⟨fun ⟨P, H, hP⟩ ↦ ?_, fun ⟨_, _, hH, h⟩ ↦ hH.hasRootedPartition h⟩
  have := hP.hasTreewidthLE.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  let e' : H.comap e.symm ≃g H := .comap e.symm H
  exact ⟨n, H.comap e.symm, hP.hasTreewidthLE.of_isContained ⟨e'.toCopy⟩,
    (hP.isGraphPartition.isContained_strongProd_top hP.encard_le).trans
      ⟨(e'.symm.strongProdCongr .refl).toCopy⟩⟩

/-- **Graph-partitions and strong products.** A graph has a graph-partition into parts of at most
`q` vertices, with a graph of treewidth at most `k` on the parts, exactly when it is isomorphic to a
subgraph of the strong product `H ⊠ K_q` for some graph `H` of treewidth at most `k`. -/
theorem hasRootedPartition_univ_empty_iff : G.HasRootedPartition k q univ ∅ ↔
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.HasTreewidthLE k ∧
      G ⊑ H ⊠ (⊤ : SimpleGraph (Fin q)) := by
  simp_rw [hasRootedPartition_empty_iff, isContained_congr_left (induceUnivIso G)]

/-- **Treewidth from a graph-partition.** If the subgraph of `G` induced on `s` has a
graph-partition into parts of at most `q` vertices, with a graph of treewidth at most `k` on the
parts, then it has a tree decomposition whose bags have at most `(k + 1) * q` vertices. -/
theorem HasRootedPartition.hasTreewidthLE_induce (h : G.HasRootedPartition k q s R)
    (hl : (k + 1) * q ≤ l + 1) : (G.induce s).HasTreewidthLE l := by
  obtain ⟨n, H, hH, hGH⟩ :=
    hasRootedPartition_empty_iff.1 (h.mono le_rfl le_rfl (empty_subset R))
  obtain ⟨f, hadj, hf⟩ := isContained_strongProd_top_iff.1 hGH
  exact hH.blowUp (q := q) (by simpa using hf) hadj hl

/-- The subgraph of `G` induced on `s` has a graph-partition into single vertices, with a graph of
treewidth at most `k` on the parts, exactly when it has treewidth at most `k`. -/
theorem hasRootedPartition_one_empty_iff :
    G.HasRootedPartition k 1 s ∅ ↔ (G.induce s).HasTreewidthLE k := by
  refine ⟨fun h ↦ h.hasTreewidthLE_induce (by simp), fun h ↦ h.hasRootedPartition ?_⟩
  refine isContained_strongProd_top_iff.2 ⟨id, fun _ _ h ↦ .inr h, fun w ↦ ?_⟩
  simp

/-- A graph has a graph-partition into single vertices, with a graph of treewidth at most `k` on the
parts, exactly when it has treewidth at most `k`. -/
@[simp]
theorem hasRootedPartition_one_univ_empty_iff :
    G.HasRootedPartition k 1 univ ∅ ↔ G.HasTreewidthLE k :=
  hasRootedPartition_one_empty_iff.trans
    ⟨fun h ↦ h.of_isContained ⟨(induceUnivIso G).symm.toCopy⟩,
      fun h ↦ h.of_isContained ⟨(induceUnivIso G).toCopy⟩⟩

end SimpleGraph
