/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Flap
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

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

## Main results

* `SimpleGraph.exists_connected_or_exists_forall_isFlap_disjoint`: the connecting lemma.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  Lemma 2.1.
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
  by_contra! h
  have hsum : ∑ m ∈ Finset.range t, (smallReach G A k (m + 1) \ smallReach G A k m).ncard ≤
      Nat.card V * k := by
    suffices H : ∑ m ∈ Finset.range t, (smallReach G A k (m + 1) \ smallReach G A k m).ncard =
        (smallReach G A k t).ncard by
      rw [H]
      exact (ncard_le_card _).trans (by simp [Nat.card_prod])
    clear h ht
    induction t with
    | zero => simp [smallReach_zero]
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, add_comm,
        ncard_sdiff_add_ncard_of_subset (smallReach_mono t.le_succ)]
  have hlt : ∑ _m ∈ Finset.range t, Nat.card V * k <
      ∑ m ∈ Finset.range t, t * (smallReach G A k (m + 1) \ smallReach G A k m).ncard :=
    Finset.sum_lt_sum_of_nonempty ⟨0, by simpa⟩ fun m hm ↦ h m (Finset.mem_range.mp hm)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at hlt
  exact absurd (Nat.lt_of_mul_lt_mul_left hlt) hsum.not_gt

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

end SimpleGraph
