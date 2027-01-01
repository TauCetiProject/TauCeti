/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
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
* `SimpleGraph.HasRootedPartition G k q s R`: the subgraph of `G` induced on `s` has a
  graph-partition with parts of at most `q` vertices and a graph of treewidth at most `k` on the
  parts, in which the members of `R` are pairwise adjacent parts. For `R = ∅` this is a
  `(k, q)`-partition in the sense of Joret, Lochet and Seweryn.

## Main results

* `SimpleGraph.HasRootedPartition.hasTreewidthLE_induce`: the resulting bound on the treewidth.
* `SimpleGraph.hasRootedPartition_sUnion`: at most `k + 1` disjoint sets, pairwise adjacent.
* `SimpleGraph.HasRootedPartition.union`: gluing two partitions along common roots.
* `SimpleGraph.HasRootedPartition.insert`: adding a part that is joined only to the roots.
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

/-- The subgraph of `G` induced on `s` has a graph-partition into parts of at most `q` vertices,
with a graph of treewidth at most `k` on the parts, that is **rooted** at `R`: the members of `R`
are parts, and they are pairwise adjacent.

A bound `p` on the sizes of the parts that is not a natural number can be replaced by `⌊p⌋₊`
(`SimpleGraph.hasRootedPartition_floor_iff`). -/
def HasRootedPartition (G : SimpleGraph V) (k q : ℕ) (s : Set V) (R : Set (Set V)) : Prop :=
  ∃ (P : _root_.Partition s) (H : SimpleGraph P), G.IsGraphPartition P H ∧
    (∀ X ∈ P, X.encard ≤ q) ∧ H.HasTreewidthLE k ∧ R ⊆ P ∧ H.IsClique (Subtype.val ⁻¹' R)

theorem hasRootedPartition_iff : G.HasRootedPartition k q s R ↔
    ∃ (P : _root_.Partition s) (H : SimpleGraph P), G.IsGraphPartition P H ∧
      (∀ X ∈ P, X.encard ≤ q) ∧ H.HasTreewidthLE k ∧ R ⊆ P ∧ H.IsClique (Subtype.val ⁻¹' R) :=
  Iff.rfl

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
  exact exists₂_congr fun P H ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₂_congr fun X hX ↦ key hX

namespace HasRootedPartition

/-- The roots may be dropped, and the bounds may be raised. -/
theorem mono (h : G.HasRootedPartition k q s R) (hkl : k ≤ l) (hq : q ≤ q') (hR : R' ⊆ R) :
    G.HasRootedPartition l q' s R' := by
  obtain ⟨P, H, hPH, hP, hH, hRP, hRH⟩ := h
  exact ⟨P, H, hPH, fun X hX ↦ (hP X hX).trans (mod_cast hq), hH.mono hkl, hR.trans hRP,
    hRH.subset (preimage_mono hR)⟩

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

/-! ### Graphs on sets of vertices

To combine graphs on the parts of different partitions, it is convenient to regard them as graphs on
all sets of vertices. -/

/-- A rooted partition from a graph on all sets of vertices. -/
private theorem HasRootedPartition.of_induce (P : _root_.Partition s) (K : SimpleGraph (Set V))
    (hPK : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → K.Adj X Y)
    (hP : ∀ X ∈ P, X.encard ≤ q) (hK : (K.induce (P : Set (Set V))).HasTreewidthLE k)
    (hRP : R ⊆ P) (hRK : K.IsClique R) : G.HasRootedPartition k q s R :=
  ⟨P, K.induce (P : Set (Set V)), fun X Y hXY x hx y hy h ↦
    hPK X X.property Y Y.property (Subtype.coe_ne_coe.2 hXY) x hx y hy h, hP, hK, hRP,
    isClique_induce_iff.2 (hRK.subset (image_preimage_subset _ _))⟩

/-- The graph on the parts of a rooted partition as a graph on all sets of vertices. -/
private theorem HasRootedPartition.exists_induce (h : G.HasRootedPartition k q s R) :
    ∃ (P : _root_.Partition s) (K : SimpleGraph (Set V)),
      (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → K.Adj X Y) ∧
      (∀ X ∈ P, X.encard ≤ q) ∧ (K.induce (P : Set (Set V))).HasTreewidthLE k ∧ R ⊆ P ∧
      K.IsClique R ∧ K.support ⊆ P := by
  obtain ⟨P, H, hPH, hP, hH, hRP, hRH⟩ := h
  let K : SimpleGraph (Set V) := spanningCoe (s := (P : Set (Set V))) H
  have hK : K.induce (P : Set (Set V)) = H := induce_spanningCoe
  have hadj {X Y : P} : K.Adj X Y ↔ H.Adj X Y := by rw [← hK, induce_adj]
  refine ⟨P, K, fun X hX Y hY hXY x hx y hy h ↦ ?_, hP, hK.symm ▸ hH, hRP,
    fun X hX Y hY hXY ↦ ?_, ?_⟩
  · exact hadj (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩).2 (hPH (by simpa using hXY) hx hy h)
  · exact hadj (X := ⟨X, hRP hX⟩) (Y := ⟨Y, hRP hY⟩).2 (hRH hX hY (by simpa using hXY))
  · rw [support_spanningCoe]
    exact Subtype.coe_image_subset _ _

/-! ### Constructions -/

/-- At most `k + 1` disjoint nonempty sets of at most `q` vertices are the parts of a rooted
partition of their union, all of them roots: take the complete graph on the parts. -/
theorem hasRootedPartition_sUnion (hR : R.PairwiseDisjoint id) (hne : ∀ X ∈ R, X.Nonempty)
    (hcard : R.encard ≤ k + 1) (hq : ∀ X ∈ R, X.encard ≤ q) :
    G.HasRootedPartition k q (⋃₀ R) R := by
  have hfin : R.Finite := finite_of_encard_le_coe (k := k + 1) (mod_cast hcard)
  have := hfin.to_subtype
  refine .of_induce ⟨R, hR.sSupIndep, fun h ↦ (hne _ h).ne_empty rfl, rfl⟩ ⊤
    (fun _ _ _ _ h _ _ _ _ _ ↦ h) hq (hasTreewidthLE_of_card_le _ ?_) subset_rfl (.top _)
  rw [← hfin.cast_ncard_eq] at hcard
  exact (Nat.card_coe_set_eq R).trans_le (mod_cast hcard)

namespace HasRootedPartition

/-- **Gluing rooted partitions.** Let `s` and `t` be sets of vertices whose common vertices all lie
in members of `R`, such that no edge joins `s \ t` to `t \ s`. If the subgraphs induced on `s` and
on `t` have partitions rooted at `R`, so has the subgraph induced on `s ∪ t`. If the partition of
`t` is rooted at a larger set `R'`, then so is the partition of `s ∪ t`. -/
theorem union (hs : G.HasRootedPartition k q s R) (ht : G.HasRootedPartition k q t R')
    (hR : R ⊆ R') (hst : s ∩ t ⊆ ⋃₀ R)
    (hG : ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ t → G.Adj u v → u ∈ t ∨ v ∈ s) :
    G.HasRootedPartition k q (s ∪ t) R' := by
  obtain ⟨P, K, hPK, hP, hK, hRP, hRK, hKP⟩ := hs.exists_induce
  obtain ⟨Q, L, hQL, hQ, hL, hRQ, hRL, hLQ⟩ := ht.exists_induce
  -- A part of one partition that meets a part of the other is a root, so the two are equal.
  have meet {X Y : Set V} (hX : X ∈ P) (hY : Y ∈ Q) {x : V} (hxX : x ∈ X) (hxY : x ∈ Y) :
      X ∈ R ∧ X = Y := by
    obtain ⟨Z, hZ, hxZ⟩ := hst ⟨P.subset_of_mem hX hxX, Q.subset_of_mem hY hxY⟩
    obtain rfl := P.eq_of_mem_of_mem hX (hRP hZ) hxX hxZ
    exact ⟨hZ, Q.eq_of_mem_of_mem (hRQ (hR hZ)) hY hxZ hxY⟩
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
      (hy : y ∈ Y) (h : G.Adj x y) : (K ⊔ L).Adj X Y := by
    obtain hxt | hys := hG (P.subset_of_mem hX hx) (Q.subset_of_mem hY hy) h
    · obtain ⟨Z, hZ, hxZ⟩ := Q.mem_iff_exists.1 hxt
      obtain rfl := (meet hX hZ hx hxZ).2
      exact .inr (hQL X hZ Y hY hXY x hx y hy h)
    · obtain ⟨Z, hZ, hyZ⟩ := P.mem_iff_exists.1 hys
      obtain rfl := (meet hZ hY hyZ hy).2
      exact .inl (hPK X hX Z hZ hXY x hx y hy h)
  refine .of_induce PQ (K ⊔ L) ?_ (fun X hX ↦ hX.elim (hP X) (hQ X))
    (hK.induce_sup hL hKP hLQ (hRK.subset hinter) (hRL.subset (hinter.trans hR)))
    (hRQ.trans subset_union_right) (hRL.mono le_sup_right)
  rintro X (hX | hX) Y (hY | hY) hXY x hx y hy h
  exacts [.inl (hPK X hX Y hY hXY x hx y hy h), cross hX hY hXY hx hy h,
    (cross hY hX hXY.symm hy hx h.symm).symm, .inr (hQL X hX Y hY hXY x hx y hy h)]

/-- **Adding a part to a rooted partition.** Let `X` be a nonempty set of at most `q` vertices
outside `s`, such that every edge between `X` and `s` ends in a member of `R`. If `R` has at most
`k` members and the subgraph induced on `s` has a partition rooted at `R`, then the subgraph induced
on `X ∪ s` has a partition rooted at `R` and `X`. -/
protected theorem insert (h : G.HasRootedPartition k q s R) (hR : R.encard ≤ k) (hX : X.Nonempty)
    (hXq : X.encard ≤ q) (hXs : Disjoint X s)
    (hG : ∀ ⦃x⦄, x ∈ X → ∀ ⦃v⦄, v ∈ s → G.Adj x v → v ∈ ⋃₀ R) :
    G.HasRootedPartition k q (X ∪ s) (insert X R) := by
  have hRs : ⋃₀ R ⊆ s := sUnion_subset fun Y hY ↦ h.subset_of_mem hY
  have hXR : G.HasRootedPartition k q (⋃₀ insert X R) (insert X R) := by
    refine hasRootedPartition_sUnion ?_ ?_ ?_ ?_
    · exact h.pairwiseDisjoint.insert fun Y hY _ ↦ hXs.mono_right (h.subset_of_mem hY)
    · exact forall_mem_insert.2 ⟨hX, fun Y hY ↦ h.nonempty_of_mem hY⟩
    · exact (encard_insert_le R X).trans (by gcongr)
    · exact forall_mem_insert.2 ⟨hXq, fun Y hY ↦ h.encard_le_of_mem hY⟩
  rw [sUnion_insert] at hXR
  have hunion : s ∪ (X ∪ ⋃₀ R) = X ∪ s := by
    rw [union_left_comm, union_eq_left.2 hRs]
  rw [← hunion]
  refine h.union hXR (subset_insert X R) ?_ ?_
  · rintro v ⟨hvs, hvX | hvR⟩
    exacts [(hXs.notMem_of_mem_left hvX hvs).elim, hvR]
  · rintro u hu v (hv | hv) huv
    exacts [.inl (.inr (hG hv hu huv.symm)), .inr (hRs hv)]

end HasRootedPartition

/-! ### Strong products and treewidth -/

/-- A subgraph of the strong product of a graph of treewidth at most `k` with a complete graph on
`q` vertices has a partition into the fibres of the first coordinate. -/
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

/-- The subgraph of `G` induced on `s` has a graph-partition into parts of at most `q` vertices,
with a graph of treewidth at most `k` on the parts, exactly when it is isomorphic to a subgraph of
the strong product `H ⊠ K_q` for some graph `H` of treewidth at most `k`. -/
theorem hasRootedPartition_empty_iff : G.HasRootedPartition k q s ∅ ↔
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.HasTreewidthLE k ∧
      G.induce s ⊑ H ⊠ (⊤ : SimpleGraph (Fin q)) := by
  refine ⟨fun ⟨P, H, hPH, hP, hH, _⟩ ↦ ?_, fun ⟨_, _, hH, h⟩ ↦ hH.hasRootedPartition h⟩
  have := hH.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  have hmem (v : s) : ∃ X : P, (v : V) ∈ (X : Set V) := by
    simpa using P.mem_iff_exists.1 v.property
  choose f hf using hmem
  let e' : H.comap e.symm ≃g H := .comap e.symm H
  refine ⟨n, H.comap e.symm, hH.of_isContained ⟨e'.toCopy⟩,
    .trans (isContained_strongProd_top_iff.2 ⟨f, fun u v h ↦ ?_, fun X ↦ ?_⟩)
      ⟨(e'.symm.strongProdCongr .refl).toCopy⟩⟩
  · exact or_iff_not_imp_left.2 fun hne ↦ hPH hne (hf u) (hf v) h
  · rw [← Subtype.val_injective.encard_image]
    refine (encard_le_encard ?_).trans ((hP X X.property).trans (by simp))
    rintro _ ⟨v, rfl, rfl⟩
    exact hf v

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

/-- A graph has a graph-partition into single vertices with a graph of treewidth at most `k` on the
parts exactly when it has treewidth at most `k`. -/
@[simp]
theorem hasRootedPartition_one_univ_empty_iff :
    G.HasRootedPartition k 1 univ ∅ ↔ G.HasTreewidthLE k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.hasRootedPartition ?_⟩
  · exact (h.hasTreewidthLE_induce (by simp)).of_isContained ⟨(induceUnivIso G).symm.toCopy⟩
  · refine isContained_strongProd_top_iff.2 ⟨Subtype.val, fun _ _ h ↦ .inr h, fun w ↦ ?_⟩
    simp [encard_le_one_iff]

end SimpleGraph
