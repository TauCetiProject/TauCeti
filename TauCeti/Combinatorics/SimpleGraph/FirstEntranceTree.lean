/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import TauCeti.Combinatorics.SimpleGraph.RootedForest

/-!
# The first-entrance tree of a path

For a path `ω : ℕ → V` in a finite type, every vertex `u ≠ ω 0` that the path visits is entered
for the first time at some time `τ_u ≥ 1`, coming from the vertex `ω (τ_u - 1)`. The
*first-entrance tree* of `ω` is the set of the pairs `s(u, ω (τ_u - 1))` over these vertices.
Equivalently, it is the set of the pairs `s(ω (n + 1), ω n)` over the times `n` at which the path
steps to a vertex it has not visited before.

When the path visits every vertex, the first-entrance tree is a tree on the whole vertex type: the
vertex from which the path first enters `u` was visited before `u`, so following these pairs back
from any vertex leads to `ω 0`, and there is exactly one pair for each vertex other than `ω 0`. If
moreover each move of the path is along an edge of a graph `G`, the first-entrance tree is a
spanning tree of `G`. The first-entrance tree is a measurable function of the path, for the product
σ-algebra on `ℕ → V`.

For the random walk of a connected electrical network, the Aldous–Broder theorem says that the
first-entrance tree has the law of the weighted uniform spanning tree.

## Main definitions

* `TauCeti.firstEntranceTree`: the first-entrance tree of a path.

## Main results

* `TauCeti.mem_firstEntranceTree`: the pairs of the first-entrance tree are the pairs
  `s(ω (n + 1), ω n)` at the times `n` at which the path enters a new vertex.
* `TauCeti.firstEntranceTree_congr`: the first-entrance tree of a path depends only on the path up
  to the time by which it has visited every vertex.
* `TauCeti.firstEntranceTree_eq_image`: for a path visiting every vertex, the first-entrance tree is
  the image of the vertices other than `ω 0` under `u ↦ s(u, ω (τ_u - 1))`.
* `TauCeti.isTree_firstEntranceTree`: the first-entrance tree of a path visiting every vertex is a
  tree.
* `TauCeti.firstEntranceTree_mem_spanningTrees`: the first-entrance tree of a path visiting every
  vertex and moving along the edges of `G` is a spanning tree of `G`.
* `TauCeti.measurable_firstEntranceTree`: the first-entrance tree is a measurable function of the
  path.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §4.4.
* D. J. Aldous, The random walk construction of uniform spanning trees and uniform labelled trees,
  *SIAM Journal on Discrete Mathematics* 3 (1990), 450–465.
* A. Z. Broder, Generating random spanning trees, *30th Annual Symposium on Foundations of
  Computer Science* (1989), 442–447.
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The first-entrance tree of a path `ω : ℕ → V`: for every vertex `u ≠ ω 0` that the path visits,
the pair joining `u` to the state `ω (τ_u - 1)` just before the first visit `τ_u` to `u`. -/
noncomputable def firstEntranceTree (ω : ℕ → V) : Finset (Sym2 V) :=
  univ.biUnion fun u =>
    if h : ∃ n, ω n = u then (if u = ω 0 then ∅ else {s(u, ω (Nat.find h - 1))}) else ∅

/-- **The pairs of the first-entrance tree.** A pair lies in the first-entrance tree of `ω` exactly
when it is `s(ω (n + 1), ω n)` for a time `n` at which the path steps to a vertex it has not
visited before. -/
theorem mem_firstEntranceTree {ω : ℕ → V} {e : Sym2 V} :
    e ∈ firstEntranceTree ω ↔ ∃ n, (∀ k ≤ n, ω k ≠ ω (n + 1)) ∧ s(ω (n + 1), ω n) = e := by
  classical
  simp only [firstEntranceTree, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu⟩
    by_cases h : ∃ n, ω n = u
    · by_cases hu0 : u = ω 0
      · simp [hu0] at hu
      · simp only [h, hu0, ↓reduceDIte, ↓reduceIte, mem_singleton] at hu
        -- The first visit to `u` is at a positive time `n + 1`.
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero
          fun h0 => hu0 (((Nat.find_eq_zero h).1 h0).symm)
        have hspec : ω (n + 1) = u := hn ▸ Nat.find_spec h
        refine ⟨n, fun k hk hk' => Nat.find_min h (by omega : k < Nat.find h) (hk'.trans hspec),
          ?_⟩
        rw [hu, hspec, hn, Nat.add_sub_cancel]
    · simp [h] at hu
  · rintro ⟨n, hnew, rfl⟩
    have h : ∃ m, ω m = ω (n + 1) := ⟨n + 1, rfl⟩
    have hfind : Nat.find h = n + 1 :=
      (Nat.find_eq_iff h).2 ⟨rfl, fun k hk => hnew k (by omega)⟩
    refine ⟨ω (n + 1), ?_⟩
    simp [h, hfind, (hnew 0 (Nat.zero_le n)).symm]

/-- A constant path has the empty first-entrance tree. -/
@[simp]
theorem firstEntranceTree_const (x : V) : firstEntranceTree (fun _ : ℕ => x) = ∅ :=
  eq_empty_of_forall_notMem fun _ he => by
    obtain ⟨n, hnew, -⟩ := mem_firstEntranceTree.1 he
    exact hnew 0 (Nat.zero_le n) rfl

omit [Fintype V] [DecidableEq V] in
/-- A path that has visited every vertex by time `m` enters no new vertex after time `m`. -/
private theorem lt_of_forall_ne {ω : ℕ → V} {m n : ℕ} (hcover : ∀ u, ∃ k ≤ m, ω k = u)
    (hnew : ∀ k ≤ n, ω k ≠ ω (n + 1)) : n < m := by
  obtain ⟨k, hk, hku⟩ := hcover (ω (n + 1))
  by_contra hmn
  exact hnew k (by omega) hku

/-- **The first-entrance tree depends only on the path up to its cover time.** If `ω` has visited
every vertex by time `m` and `ω'` agrees with `ω` up to time `m`, they have the same first-entrance
tree. -/
theorem firstEntranceTree_congr {ω ω' : ℕ → V} {m : ℕ} (hcover : ∀ u, ∃ k ≤ m, ω k = u)
    (h : ∀ n ≤ m, ω' n = ω n) : firstEntranceTree ω' = firstEntranceTree ω := by
  have hcover' : ∀ u, ∃ k ≤ m, ω' k = u := fun u =>
    (hcover u).imp fun k ⟨hk, hku⟩ => ⟨hk, (h k hk).trans hku⟩
  ext e
  simp only [mem_firstEntranceTree]
  constructor
  · rintro ⟨n, hnew, rfl⟩
    have hn := lt_of_forall_ne hcover' hnew
    refine ⟨n, fun k hk => ?_, by rw [h (n + 1) hn, h n (by omega)]⟩
    rw [← h k (by omega), ← h (n + 1) hn]
    exact hnew k hk
  · rintro ⟨n, hnew, rfl⟩
    have hn := lt_of_forall_ne hcover hnew
    refine ⟨n, fun k hk => ?_, by rw [h (n + 1) hn, h n (by omega)]⟩
    rw [h k (by omega), h (n + 1) hn]
    exact hnew k hk

section Covering

variable {ω : ℕ → V}

/-- **The first-entrance tree of a covering path.** For a path visiting every vertex, the
first-entrance tree consists of the pairs `s(u, ω (τ_u - 1))` over the vertices `u ≠ ω 0`, where
`τ_u` is the first time the path visits `u`. -/
theorem firstEntranceTree_eq_image (hcover : ∀ u, ∃ n, ω n = u) :
    firstEntranceTree ω =
      (univ.erase (ω 0)).image fun u => s(u, ω (Nat.find (hcover u) - 1)) := by
  classical
  ext e
  simp only [firstEntranceTree, mem_biUnion, mem_univ, true_and, mem_image, mem_erase]
  refine exists_congr fun u => ?_
  by_cases hu0 : u = ω 0
  · simp [hu0]
  · simp only [hcover u, hu0, ↓reduceDIte, ↓reduceIte, mem_singleton]
    simp [hu0, eq_comm]

omit [Fintype V] in
/-- The vertex from which a covering path first enters `u ≠ ω 0` is visited before `u`. -/
private theorem find_lt_find (hcover : ∀ u, ∃ n, ω n = u) {u : V} (hu : u ≠ ω 0) :
    Nat.find (hcover (ω (Nat.find (hcover u) - 1))) < Nat.find (hcover u) := by
  have hpos : Nat.find (hcover u) ≠ 0 := fun h0 => hu ((Nat.find_eq_zero _).1 h0).symm
  exact (Nat.find_min' (hcover _) rfl).trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero hpos) Nat.one_pos)

omit [Fintype V] in
/-- The pair `s(u, ω (τ_u - 1))` of a covering path is not a loop. -/
private theorem ne_apply_find_sub_one (hcover : ∀ u, ∃ n, ω n = u) {u : V} (hu : u ≠ ω 0) :
    u ≠ ω (Nat.find (hcover u) - 1) := fun h => by
  have := find_lt_find hcover hu
  simp only [← h, lt_self_iff_false] at this

/-- **The first-entrance tree is a tree.** The first-entrance tree of a path visiting every vertex
spans a tree on the whole vertex type. -/
theorem isTree_firstEntranceTree (hcover : ∀ u, ∃ n, ω n = u) :
    (fromEdgeSet (firstEntranceTree ω : Set (Sym2 V))).IsTree := by
  set p : V → V := fun u => ω (Nat.find (hcover u) - 1)
  set H := fromEdgeSet (firstEntranceTree ω : Set (Sym2 V))
  have hFET := firstEntranceTree_eq_image hcover
  -- Every vertex is joined to `ω 0`, by induction on the time of its first visit.
  have hreach : ∀ u, H.Reachable u (ω 0) := by
    intro u
    induction hτ : Nat.find (hcover u) using Nat.strong_induction_on generalizing u with
    | _ n ih =>
      by_cases hu : u = ω 0
      · rw [hu]
      · have hadj : H.Adj u (p u) := by
          rw [fromEdgeSet_adj, hFET, coe_image, Set.mem_image]
          exact ⟨⟨u, by simpa using hu, rfl⟩, ne_apply_find_sub_one hcover hu⟩
        exact hadj.reachable.trans (ih _ (hτ ▸ find_lt_find hcover hu) (p u) rfl)
  -- Distinct vertices `u, u' ≠ ω 0` give distinct pairs: otherwise each would be visited first.
  have hinj : Set.InjOn (fun u => s(u, p u)) ↑(univ.erase (ω 0)) := by
    intro u hu u' hu' huu'
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at hu hu'
    rcases Sym2.eq_iff.1 huu' with ⟨h, -⟩ | ⟨h, h'⟩
    · exact h
    · have h₁ := find_lt_find hcover hu
      have h₂ := find_lt_find hcover hu'
      simp only [p] at h h'
      rw [h'] at h₁
      rw [← h] at h₂
      omega
  have hdiag : ∀ e ∈ firstEntranceTree ω, ¬e.IsDiag := by
    intro e he
    rw [hFET, mem_image] at he
    obtain ⟨u, hu, rfl⟩ := he
    exact Sym2.mk_isDiag_iff.not.2 (ne_apply_find_sub_one hcover (mem_erase.1 hu).1)
  have hedge : H.edgeSet = firstEntranceTree ω := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.2 fun e he hd => hdiag e he hd
  rw [isTree_iff_connected_and_card, hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, hFET,
    card_image_of_injOn hinj, card_erase_of_mem (mem_univ _), card_univ,
    Nat.card_eq_fintype_card]
  have : Nonempty V := ⟨ω 0⟩
  refine ⟨(connected_iff_exists_forall_reachable H).2 ⟨ω 0, fun u => (hreach u).symm⟩, ?_⟩
  have := Fintype.card_pos (α := V)
  omega

/-- **The first-entrance tree of a walk on a graph.** If a path visits every vertex and each of its
moves joins two adjacent vertices of `G`, its first-entrance tree is a spanning tree of `G`. -/
theorem firstEntranceTree_mem_spanningTrees (G : SimpleGraph V) [Fintype G.edgeSet]
    (hcover : ∀ u, ∃ n, ω n = u) (hstep : ∀ n, ω n ≠ ω (n + 1) → G.Adj (ω n) (ω (n + 1))) :
    firstEntranceTree ω ∈ G.spanningTrees := by
  refine mem_spanningTrees.2 ⟨fun e he => ?_, isTree_firstEntranceTree hcover⟩
  obtain ⟨n, hnew, rfl⟩ := mem_firstEntranceTree.1 he
  exact mem_edgeFinset.2 (G.mem_edgeSet.2 (hstep n (hnew n le_rfl)).symm)

end Covering

section Measurability

open MeasureTheory

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Measurability.** The first-entrance tree is a measurable function of the path, for the
product σ-algebra on `ℕ → V`. -/
@[fun_prop]
theorem measurable_firstEntranceTree :
    Measurable (firstEntranceTree : (ℕ → V) → Finset (Sym2 V)) := by
  refine measurable_finset_iff.2 fun e => ?_
  simp only [mem_firstEntranceTree]
  have hpair (i j : ℕ) : Measurable fun ω : ℕ → V => (ω i, ω j) := by fun_prop
  exact Measurable.exists fun n => Measurable.and
    (Measurable.forall fun k => measurable_const.imp
      ((measurable_of_countable fun q : V × V => q.1 ≠ q.2).comp (hpair k (n + 1))))
    ((measurable_of_countable fun q : V × V => s(q.1, q.2) = e).comp (hpair (n + 1) n))

end Measurability

end TauCeti
