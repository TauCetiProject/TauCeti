/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flap
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.LineGraph.Connected

/-!
# Small connected sets meeting given sets of vertices

Let `A i` be `k ≥ 1` sets of vertices of a graph on `n` vertices, and let `r ≥ 1`. Then either a
connected set of at most `r` vertices meets every `A i`, or at most `(k - 1) * n / r` vertices can
be deleted so that no connected component of the rest meets every `A i`. This is the connecting
lemma of Alon, Seymour and Thomas.

Order the sets as `A 0, …, A (k - 1)`. For a vertex `v` and `i < k - 1`, consider the least size of
a connected set that contains `v` and meets `A 0, …, A i`. It increases by at most one along an
edge, and at a vertex of `A (i + 1)` it does not increase when `i` is replaced by `i + 1`. For each
`m`, let `L m` be the set of pairs `(v, i)` with least size `m`. If no connected set of at most `r`
vertices meets every `A i`, then a component meeting every `A i` contains the first coordinate of a
pair in `L m`, for every `1 ≤ m ≤ ⌈r⌉`. These `⌈r⌉` sets are disjoint, so the smallest has at most
`(k - 1) * n / r` elements.

Alon, Seymour and Thomas measure distances in a graph made of `k - 1` copies of `G`; the pairs
`(v, i)` are its vertices.

There is also a form in which edges are deleted, due to Joret, Lochet and Seweryn: in a graph with
`m` edges, either a connected set of at most `r + 1` vertices meets every `A i`, or at most
`(k - 1) * m / r` edges can be deleted so that no connected component of the rest meets every `A i`.
It follows by applying the connecting lemma to the line graph.

## Main results

* `SimpleGraph.exists_connected_or_exists_forall_isFlap_disjoint`: the connecting lemma.
* `SimpleGraph.exists_connected_or_exists_forall_connectedComponent_deleteEdges_disjoint`: the
  connecting lemma for edges.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  item (2.1).
* G. Joret, W. Lochet and M. T. Seweryn, *Edge separators for graphs excluding a minor*,
  Electron. J. Combin. 30 (2023), no. 4, P4.12, <https://doi.org/10.37236/11744>, Lemma 7.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A : ℕ → Set V} {k : ℕ}

/-- The pairs `(v, i)` for which some connected set of at most `m` vertices contains `v` and meets
`A 0, …, A i`. -/
private def smallReach (G : SimpleGraph V) (A : ℕ → Set V) (k m : ℕ) : Set (V × Fin k) :=
  {p | ∃ U : Set V, (G.induce U).Connected ∧ U.Finite ∧ U.ncard ≤ m ∧ p.1 ∈ U ∧
    ∀ j ≤ (p.2 : ℕ), (A j ∩ U).Nonempty}

private theorem smallReach_mono : Monotone (smallReach G A k) :=
  fun _ _ hmn _ ⟨U, hU, hfin, hcard, h⟩ ↦ ⟨U, hU, hfin, hcard.trans hmn, h⟩

private theorem smallReach_zero : smallReach G A k 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun p ⟨U, _, hfin, hcard, hp, _⟩ ↦ ?_
  exact ((ncard_pos hfin).mpr ⟨_, hp⟩).ne' (Nat.le_zero.mp hcard)

/-- Moving along an edge costs one vertex. -/
private theorem smallReach_of_adj {m : ℕ} {u v : V} {i : Fin k} (huv : G.Adj u v)
    (hu : (u, i) ∈ smallReach G A k m) : (v, i) ∈ smallReach G A k (m + 1) := by
  obtain ⟨U, hU, hfin, hcard, huU, hA⟩ := hu
  refine ⟨U ∪ {v}, connected_induce_union hU.preconnected .of_subsingleton huU rfl huv,
    hfin.union (finite_singleton v), ?_, .inr rfl,
    fun j hj ↦ (hA j hj).mono (inter_subset_inter_right _ subset_union_left)⟩
  exact (ncard_union_le _ _).trans (by simpa using hcard)

/-- If a connected set `C` meets `A 0, …, A i` and contains no vertex whose least size at any level
is `m + 1`, then the least sizes of its vertices at level `i` are at most `m`. -/
private theorem mem_smallReach_of_connected {m : ℕ} {C : Set V} (hC : (G.induce C).Connected)
    (hCm : ∀ v ∈ C, ∀ i, (v, i) ∈ smallReach G A k (m + 1) → (v, i) ∈ smallReach G A k m)
    (i : ℕ) (hik : i < k) (hA : ∀ j ≤ i, (A j ∩ C).Nonempty) :
    ∀ v ∈ C, (v, ⟨i, hik⟩) ∈ smallReach G A k m := by
  -- Being within reach at a fixed level spreads over the connected set `C`.
  have spread (i : Fin k) {u : V} (hu : u ∈ C) (hui : (u, i) ∈ smallReach G A k m) :
      ∀ v ∈ C, (v, i) ∈ smallReach G A k m := fun v hv ↦
    (hC.preconnected ⟨u, hu⟩ ⟨v, hv⟩).imp_of_adj (p := fun w : C ↦ (w.val, i) ∈ smallReach G A k m)
      (fun _ b hab ha ↦ hCm b b.property i (smallReach_of_adj (induce_adj.mp hab) ha)) hui
  induction i with
  | zero =>
    obtain ⟨u, huA, huC⟩ := hA 0 le_rfl
    refine spread _ huC (hCm u huC _ ⟨{u}, .of_subsingleton, finite_singleton u, by simp, rfl, ?_⟩)
    simpa using huA
  | succ i ih =>
    obtain ⟨u, huA, huC⟩ := hA (i + 1) le_rfl
    refine spread _ huC ?_
    obtain ⟨U, hU, hfin, hcard, huU, hAU⟩ := ih (by lia) (fun j hj ↦ hA j (by lia)) u huC
    refine ⟨U, hU, hfin, hcard, huU, fun j hj ↦ ?_⟩
    obtain hj | rfl := Nat.le_succ_iff.mp hj
    exacts [hAU j hj, ⟨u, huA, huU⟩]

/-- Among the first `t` layers, one has at most `k * n / t` elements. -/
private theorem exists_ncard_smallReach_diff_le [Finite V] {t : ℕ} (ht : 0 < t) :
    ∃ m < t, t * (smallReach G A k (m + 1) \ smallReach G A k m).ncard ≤ Nat.card V * k := by
  have hsum : ∑ m ∈ Finset.range t, (smallReach G A k (m + 1) \ smallReach G A k m).ncard =
      (smallReach G A k t).ncard := by
    simp_rw [fun m ↦ ncard_sdiff' (smallReach_mono (G := G) (A := A) (k := k) (Nat.le_succ m))]
    simpa [smallReach_zero] using Finset.sum_range_tsub
      (f := fun m ↦ (smallReach G A k m).ncard) (fun _ _ h ↦ ncard_le_ncard (smallReach_mono h)) t
  obtain ⟨m, hm, h⟩ := Finset.exists_le_of_sum_le (s := Finset.range t) ⟨0, by simpa⟩
    (f := fun m ↦ t * (smallReach G A k (m + 1) \ smallReach G A k m).ncard)
    (g := fun _ ↦ Nat.card V * k) (by
      rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]
      gcongr
      exact (ncard_le_card _).trans (by simp [Nat.card_prod]))
  exact ⟨m, Finset.mem_range.mp hm, h⟩

/-- The connecting lemma for the `k + 1 ≥ 2` sets `A 0, …, A k`. -/
private theorem exists_connected_or_exists_forall_connected_of_nat [Finite V] (hk : 0 < k) {r : ℝ}
    (hr : 0 < r) :
    (∃ U : Set V, (G.induce U).Connected ∧ (U.ncard : ℝ) ≤ r ∧ ∀ j ≤ k, (A j ∩ U).Nonempty) ∨
    ∃ Z : Set V, (Z.ncard : ℝ) ≤ k * Nat.card V / r ∧
      ∀ C, (G.induce C).Connected → Disjoint Z C → ∃ j ≤ k, ¬(A j ∩ C).Nonempty := by
  refine or_iff_not_imp_left.mpr fun hU ↦ ?_
  obtain ⟨m, hm, hcard⟩ := exists_ncard_smallReach_diff_le (G := G) (A := A) (k := k)
    (Nat.ceil_pos.mpr hr)
  refine ⟨Prod.fst '' (smallReach G A k (m + 1) \ smallReach G A k m), ?_, fun C hC hZC ↦ ?_⟩
  · rw [le_div_iff₀ hr]
    calc _ ≤ ((smallReach G A k (m + 1) \ smallReach G A k m).ncard : ℝ) * ⌈r⌉₊ := by
          gcongr
          exacts [ncard_image_le, Nat.le_ceil r]
      _ ≤ k * Nat.card V := by
          rw [mul_comm, mul_comm (k : ℝ)]
          exact_mod_cast hcard
  · by_contra! hA
    obtain ⟨u, huA, huC⟩ := hA k le_rfl
    obtain ⟨U, hUc, -, hUm, huU, hAU⟩ := mem_smallReach_of_connected (m := m) hC
      (fun v hv i hi ↦ by_contra fun hi' ↦ hZC.notMem_of_mem_left ⟨_, ⟨hi, hi'⟩, rfl⟩ hv)
      (k - 1) (by lia) (fun j hj ↦ hA j (by lia)) u huC
    refine hU ⟨U, hUc, ?_, fun j hj ↦ ?_⟩
    · exact (Nat.cast_le.mpr hUm).trans (Nat.lt_ceil.mp hm).le
    · obtain hj | rfl := hj.lt_or_eq
      exacts [hAU j (Nat.le_sub_one_of_lt hj), ⟨u, huA, huU⟩]

/-- **The connecting lemma of Alon, Seymour and Thomas**. Let `A i` be `k ≥ 1` sets of vertices of a
graph on `n` vertices. Then either a connected set of at most `r` vertices meets every `A i`, or
some set `Z` of at most `(k - 1) * n / r` vertices has no `Z`-flap meeting every `A i`. Here `r` is
any positive real number, with `r ≥ 1` if there is only one set `A i`. -/
theorem exists_connected_or_exists_forall_isFlap_disjoint [Finite V] {ι : Type*} [Fintype ι]
    [Nonempty ι] (A : ι → Set V) {r : ℝ} (hr : 0 < r) (hr' : Subsingleton ι → 1 ≤ r) :
    (∃ U : Set V, (G.induce U).Connected ∧ (U.ncard : ℝ) ≤ r ∧ ∀ i, (A i ∩ U).Nonempty) ∨
    ∃ Z : Set V, (Z.ncard : ℝ) ≤ (Fintype.card ι - 1) * Nat.card V / r ∧
      ∀ C, G.IsFlap Z C → ∃ i, Disjoint (A i) C := by
  obtain hι | hι := subsingleton_or_nontrivial ι
  · obtain ⟨i⟩ := ‹Nonempty ι›
    obtain hA | ⟨v, hv⟩ := (A i).eq_empty_or_nonempty
    · exact .inr ⟨∅, by simp [Fintype.card_eq_one_iff.mpr ⟨i, fun j ↦ Subsingleton.elim j i⟩],
        fun C _ ↦ ⟨i, hA ▸ empty_disjoint C⟩⟩
    · exact .inl ⟨{v}, .of_subsingleton, by simpa using hr' hι,
        fun j ↦ ⟨v, Subsingleton.elim i j ▸ hv, rfl⟩⟩
  · have hcard : 1 < Fintype.card ι := Fintype.one_lt_card
    have : NeZero (Fintype.card ι) := ⟨by lia⟩
    let e := (Fintype.equivFin ι).symm
    have he (i : ι) : e (Fin.ofNat (Fintype.card ι) (e.symm i)) = i := by simp
    have hi (i : ι) : (e.symm i : ℕ) ≤ Fintype.card ι - 1 := Nat.le_sub_one_of_lt (e.symm i).isLt
    obtain ⟨U, hU, hUr, hA⟩ | ⟨Z, hZ, h⟩ :=
      exists_connected_or_exists_forall_connected_of_nat (G := G)
        (A := fun j ↦ A (e (Fin.ofNat _ j))) (k := Fintype.card ι - 1) (by lia) hr
    · exact .inl ⟨U, hU, hUr, fun i ↦ he i ▸ hA _ (hi i)⟩
    · refine .inr ⟨Z, by rwa [Nat.cast_sub hcard.le, Nat.cast_one] at hZ, fun C hC ↦ ?_⟩
      obtain ⟨j, -, hj⟩ := h C hC.connected hC.disjoint
      exact ⟨_, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hj)⟩

/-- Let `Z` be a set of edges such that every `Z`-flap of the line graph avoids, for some `i`, all
edges with an end in `A i`. If no vertex lies in every `A i`, then no component of `G` without the
edges in `Z` meets every `A i`. -/
private theorem exists_disjoint_supp_of_forall_isFlap {ι : Type*} {A : ι → Set V}
    {Z : Set G.edgeSet} (hA : ∀ x, ∃ i, x ∉ A i)
    (hZ : ∀ D, G.lineGraph.IsFlap Z D →
      ∃ i, Disjoint {e : G.edgeSet | ∃ v ∈ A i, v ∈ (e : Sym2 V)} D)
    (C : (G.deleteEdges (Subtype.val '' Z)).ConnectedComponent) : ∃ i, Disjoint (A i) C.supp := by
  refine C.ind fun x ↦ ?_
  by_contra! hC
  replace hC i : ∃ y ∈ A i, (G.deleteEdges (Subtype.val '' Z)).Reachable x y := by
    obtain ⟨y, hyA, hy⟩ := not_disjoint_iff.mp (hC i)
    exact ⟨y, hyA, ConnectedComponent.mem_supp_connectedComponentMk_iff.mp hy⟩
  by_cases! hx : ∃ e : G.edgeSet, x ∈ (e : Sym2 V) ∧ e ∉ Z
  · -- A single flap contains an edge at each vertex of the component, so it meets every `A i`.
    obtain ⟨e, hxe, he⟩ := hx
    obtain ⟨D, hD, heD⟩ := G.lineGraph.exists_isFlap_superset (X := Z) (S := {e})
      .of_subsingleton (disjoint_singleton_right.mpr he)
    obtain ⟨i, hi⟩ := hZ D hD
    obtain ⟨y, hyA, hxy⟩ := hC i
    obtain ⟨f, hf, hyf⟩ := hD.exists_mem_of_reachable_deleteEdges ⟨e, heD rfl, hxe⟩ hxy
    exact hi.notMem_of_mem_left ⟨y, hyA, hyf⟩ hf
  · -- All edges at `x` are deleted, so `x` is the only vertex of its component.
    obtain ⟨i, hi⟩ := hA x
    obtain ⟨y, hyA, hxy⟩ := hC i
    refine hi (hxy.imp_of_adj (p := (x = ·)) ?_ rfl ▸ hyA)
    rintro _ b hab rfl
    obtain ⟨hab, habZ⟩ := deleteEdges_adj.mp hab
    exact (habZ ⟨⟨_, hab⟩, hx _ (Sym2.mem_mk_left _ b), rfl⟩).elim

/-- **The connecting lemma for edges**, due to Joret, Lochet and Seweryn. Let `A i` be `k` sets of
vertices of a graph `G` with `m` edges, and let `r > 0`. Then either a connected set of at most
`r + 1` vertices meets every `A i`, or some set `F` of at most `(k - 1) * m / r` edges leaves no
component of `G` without the edges in `F` that meets every `A i`. -/
theorem exists_connected_or_exists_forall_connectedComponent_deleteEdges_disjoint
    [Finite G.edgeSet] {ι : Type*} [Fintype ι] (A : ι → Set V) {r : ℝ} (hr : 0 < r) :
    (∃ U : Finset V, (G.induce (U : Set V)).Connected ∧ (U.card : ℝ) ≤ r + 1 ∧
      ∀ i, (A i ∩ U).Nonempty) ∨
    ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (F.card : ℝ) ≤ (Fintype.card ι - 1) * G.edgeSet.ncard / r ∧
      ∀ C : (G.deleteEdges F).ConnectedComponent, ∃ i, Disjoint (A i) C.supp := by
  -- A vertex in every `A i` is a connected set.
  by_cases! hx : ∃ x, ∀ i, x ∈ A i
  · obtain ⟨x, hx⟩ := hx
    exact .inl ⟨{x}, by rw [Finset.coe_singleton]; exact .of_subsingleton, by simpa using hr.le,
      fun i ↦ ⟨x, hx i, by simp⟩⟩
  obtain hι | hι := subsingleton_or_nontrivial ι
  · -- If there is only one set `A i`, it is empty. If there is none, there is no vertex.
    refine .inr ⟨∅, by simp, ?_, ConnectedComponent.ind fun x ↦ ?_⟩
    · obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
      · have : IsEmpty V := ⟨fun x ↦ (hx x).elim fun i _ ↦ isEmptyElim i⟩
        simp [Set.eq_empty_of_isEmpty G.edgeSet]
      · simp [Fintype.card_eq_one_iff.mpr ⟨i, fun j ↦ Subsingleton.elim j i⟩]
    · obtain ⟨i, -⟩ := hx x
      refine ⟨i, Set.disjoint_left.mpr fun y hy _ ↦ ?_⟩
      obtain ⟨j, hj⟩ := hx y
      exact hj (Subsingleton.elim i j ▸ hy)
  -- Apply the connecting lemma to the edges with an end in `A i`, as vertices of the line graph.
  obtain ⟨S, hS, hSr, hA⟩ | ⟨Z, hZ, hZA⟩ :=
    G.lineGraph.exists_connected_or_exists_forall_isFlap_disjoint
      (fun i ↦ {e : G.edgeSet | ∃ v ∈ A i, v ∈ (e : Sym2 V)}) hr
      fun h ↦ (not_subsingleton ι h).elim
  · have hfin : (⋃ e ∈ S, ((e : Sym2 V) : Set V)).Finite :=
      S.toFinite.biUnion fun ⟨e, _⟩ _ ↦ by induction e with | _ a b => simp
    refine .inl ⟨hfin.toFinset, ?_, ?_, fun i ↦ ?_⟩
    · rw [hfin.coe_toFinset]
      exact connected_induce_biUnion_of_lineGraph hS
    · rw [← ncard_eq_toFinset_card _ hfin]
      calc _ ≤ ((S.ncard + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (ncard_biUnion_le_of_connected_induce_lineGraph hS)
        _ ≤ r + 1 := by push_cast; gcongr
    · obtain ⟨e, ⟨v, hv, hve⟩, he⟩ := hA i
      exact ⟨v, hv, hfin.mem_toFinset.mpr (mem_biUnion he hve)⟩
  · refine .inr ⟨Z.toFinite.toFinset.map (.subtype _), by simp, ?_, ?_⟩
    · rwa [Finset.card_map, ← ncard_eq_toFinset_card]
    · rw [Finset.coe_map, Finite.coe_toFinset]
      exact exists_disjoint_supp_of_forall_isFlap hx hZA

end SimpleGraph
