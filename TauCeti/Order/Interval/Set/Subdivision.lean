/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Lattice.Nat
import TauCeti.Data.Fin.Basic
import TauCeti.Order.Fin.Basic

/-!
# Intervals inside the cells of a subdivision

A family `s : Fin (N + 1) → α` of points in a linear order cuts out the cells
`[s i.castSucc, s i.succ]`, `i : Fin N`. If a nondegenerate interval `[c, d]` starts at or after
`s 0`, ends at or before `s (Fin.last N)`, and no point of the family lies strictly between `c`
and `d`, then `[c, d]` lies in a single cell. No monotonicity of `s` is needed. For a monotone
family from `a` to `b`, every point of the family lies in `[a, b]`.

Points in `(τ 0, τ n]` likewise lie in one of the cells `(τ j, τ (j + 1)]`, `j < n`,
even when the sequence `τ` is not monotone. If `τ` is monotone up to `n`, this cell is unique, so
finite sums over such points split along the cells, and a function constant on the cells, written as
a sum of indicators, takes the value of that cell. For a monotone sequence, the wider intervals
`[τ j, τ (j + k + 1))` overlap at most `k + 1` at a time.

## Main results

* `Monotone.lt_of_lt_succ_of_castSucc_lt`: a point below the right endpoint of an earlier cell
  lies below any point above the left endpoint of a later cell.
* `Monotone.pairwise_disjoint_on_Ioc_castSucc_succ`: the half-open cells of a monotone family are
  pairwise disjoint.
* `IsGLB.exists_mem_Ioc_succ`: a point above the infimum and at most the first term of a
  sequence lies in a successive half-open cell.
* `TauCeti.exists_lt_mem_Ioc_of_mem_Ioc`: a point between the first and last entries of a
  finite sequence lies in a successive half-open cell.
* `TauCeti.le_zero_or_exists_lt_mem_Icc`: a point at or below `τ n` lies at or below `τ 0` or in
  a successive closed cell;
* `StrictMono.eq_succ_and_eq_of_mem_Icc`, `StrictMono.eq_zero_and_eq_of_le_of_mem_Icc`: for a
  strictly monotone sequence, two closed cells, or a closed cell and `(-∞, τ 0]`, meet only in
  their common endpoint;
* `MonotoneOn.notMem_Ioc_of_mem_Ioc_of_ne`, `MonotoneOn.injOn_prodMk_succ`: distinct cells of a
  monotone sequence are disjoint, and a nonempty cell determines its index;
* `MonotoneOn.card_filter_range_mem_Ioc_eq_one`: for a sequence monotone up to `n`, that cell is
  unique;
* `Monotone.encard_setOf_mem_Ico_le`: for a monotone sequence, each point lies in at most
  `k + 1` of the overlapping intervals `[τ j, τ (j + k + 1))`;
* `MonotoneOn.sum_eq_sum_range_sum_filter_mem_Ioc`: for a sequence monotone up to `n`, finite sums
  over points of `(τ 0, τ n]` split along the cells;
* `MonotoneOn.sum_range_eq_of_forall_add_eq`: a function of intervals that is additive over adjacent
  intervals is the sum of its values over the cells of a sequence monotone up to `n`;
* `MonotoneOn.sum_filter_lt_eq_sum_range`: in a sum over the cells of a monotone sequence, the cells
  reduced to its greatest point can be left out;
* `MonotoneOn.exists_mem_Ioc_sum_indicator_eq`: a function constant on the cells of a monotone
  sequence takes at a point the value given by the cell of this point;
* `TauCeti.exists_Icc_subset_Icc_castSucc_succ`: an interval meeting no point of the family in
  its interior lies in a single cell;
* `TauCeti.ne_zero_of_map_zero_of_map_last`: a family from `a` to `b ≠ a` has at least one cell;
* `TauCeti.exists_mem_Icc_castSucc_succ_of_map_zero_of_map_last`: every point of `[a, b]` lies in
  a cell of a family from `a` to `b ≠ a`;
* `Monotone.mem_Icc_iff_exists_mem_Icc_castSucc_succ`: the closed cells of a monotone family
  with at least one cell cover exactly the interval between its first and last entries;
* `Monotone.mem_Icc_of_map_zero_of_map_last`: every point of a monotone subdivision from `a` to
  `b` lies in `Icc a b`;
* `Monotone.mem_uIcc_of_map_zero_of_map_last`: every point of a monotone subdivision from `a` to
  `b` lies in `uIcc a b`;
* `MonotoneOn.mem_Icc_of_map_zero_of_map_last`: for a sequence `τ : ℕ → α` monotone up to `n`, from
  `τ 0 = a` to `τ n = b`, the points `τ i` with `i ≤ n` lie in `Icc a b`.
-/

public section

open Set

/-- A nonincreasing sequence is strictly below `t` exactly at indices greater than `n`
if and only if `t` lies in the half-open cell `(x (n + 1), x n]`. -/
theorem Antitone.preimage_Iio_eq_Ioi_iff {α : Type*} [LinearOrder α] {x : ℕ → α}
    (hx : Antitone x) {t : α} {n : ℕ} :
    x ⁻¹' Iio t = Ioi n ↔ t ∈ Ioc (x (n + 1)) (x n) := by
  simp only [Set.ext_iff, mem_preimage, mem_Iio, mem_Ioi]
  constructor
  · intro h
    exact ⟨(h _).mpr (Nat.lt_succ_self n), le_of_not_gt fun ht ↦ lt_irrefl n ((h n).mp ht)⟩
  · intro ht i
    exact ⟨fun hi ↦ lt_of_not_ge fun h ↦ hi.not_ge (ht.2.trans (hx h)),
      fun hi ↦ (hx hi).trans_lt ht.1⟩

/-- A point above the infimum and at most the initial value lies in a consecutive band. -/
theorem IsGLB.exists_mem_Ioc_succ {α : Type*} [LinearOrder α] {x : ℕ → α} {a : α}
    (hx : IsGLB (range x) a) {t : α} (ht : t ∈ Ioc a (x 0)) :
    ∃ n, t ∈ Ioc (x (n + 1)) (x n) := by
  obtain ⟨_, ⟨k, rfl⟩, _, hk⟩ := hx.exists_between ht.1
  obtain ⟨n, hn, hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n ↦ x n < t) ht.2.not_gt ⟨k, hk⟩
  exact ⟨n, hn', not_lt.mp hn⟩

namespace TauCeti

/-- A point in `(τ 0, τ n]` lies in a successive cell `(τ j, τ (j + 1)]` with `j < n`.
The sequence need not be monotone. -/
theorem exists_lt_mem_Ioc_of_mem_Ioc {α : Type*} [LinearOrder α] {τ : ℕ → α}
    {n : ℕ} {t : α} (ht : t ∈ Ioc (τ 0) (τ n)) :
    ∃ j < n, t ∈ Ioc (τ j) (τ (j + 1)) := by
  induction n with
  | zero => exact (ht.1.not_ge ht.2).elim
  | succ n ih =>
    by_cases htn : t ≤ τ n
    · obtain ⟨j, hj, htj⟩ := ih ⟨ht.1, htn⟩
      exact ⟨j, hj.trans (Nat.lt_succ_self n), htj⟩
    · exact ⟨n, Nat.lt_succ_self n, lt_of_not_ge htn, ht.2⟩

/-- A point at or below `τ n` either lies at or below `τ 0` or in a successive closed cell
`[τ j, τ (j + 1)]` with `j < n`. The sequence need not be monotone. This is the closed-cell
companion of `TauCeti.exists_lt_mem_Ioc_of_mem_Ioc`: with `n = 0` the first alternative is the
hypothesis itself. -/
theorem le_zero_or_exists_lt_mem_Icc {α : Type*} [LinearOrder α] {τ : ℕ → α}
    {n : ℕ} {t : α} (ht : t ≤ τ n) :
    t ≤ τ 0 ∨ ∃ j < n, t ∈ Icc (τ j) (τ (j + 1)) := by
  induction n with
  | zero => exact Or.inl ht
  | succ n ih =>
    by_cases htn : t ≤ τ n
    · rcases ih htn with h | ⟨j, hj, htj⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, htj⟩
    · exact Or.inr ⟨n, Nat.lt_succ_self n, le_of_lt (lt_of_not_ge htn), ht⟩

/-- In a strictly monotone subdivision two distinct closed cells meet only in their common
endpoint: a point of both `[τ i, τ (i + 1)]` and `[τ j, τ (j + 1)]` with `i < j` forces
`j = i + 1` and pins the point to `τ j`. -/
theorem _root_.StrictMono.eq_succ_and_eq_of_mem_Icc {α : Type*} [LinearOrder α] {τ : ℕ → α}
    (hτ : StrictMono τ) {i j : ℕ} (hij : i < j) {t : α}
    (hi : t ∈ Icc (τ i) (τ (i + 1))) (hj : t ∈ Icc (τ j) (τ (j + 1))) :
    j = i + 1 ∧ t = τ j := by
  have hj' : j ≤ i + 1 := hτ.le_iff_le.mp (hj.1.trans hi.2)
  have he : j = i + 1 := le_antisymm hj' hij
  refine ⟨he, le_antisymm ?_ hj.1⟩
  simpa only [he] using hi.2

/-- In a strictly monotone subdivision only the first closed cell reaches down to `τ 0`: a point
at or below `τ 0` lying in `[τ i, τ (i + 1)]` forces `i = 0` and pins the point to `τ 0`. -/
theorem _root_.StrictMono.eq_zero_and_eq_of_le_of_mem_Icc {α : Type*} [LinearOrder α] {τ : ℕ → α}
    (hτ : StrictMono τ) {i : ℕ} {t : α} (ht : t ≤ τ 0) (hi : t ∈ Icc (τ i) (τ (i + 1))) :
    i = 0 ∧ t = τ 0 := by
  have hzero : i = 0 := Nat.eq_zero_of_le_zero (hτ.le_iff_le.mp (hi.1.trans ht))
  exact ⟨hzero, le_antisymm ht (by simpa only [hzero] using hi.1)⟩

/-- In a monotone subdivision, a point below the right endpoint of cell `i` lies below
any point above the left endpoint of cell `k` when `i < k`. -/
theorem _root_.Monotone.lt_of_lt_succ_of_castSucc_lt {β : Type*} [Preorder β] {n : ℕ}
    {a : Fin (n + 1) → β} (ha : Monotone a) {i k : Fin n} (hik : i < k) {u v : β}
    (hu : u < a i.succ) (hv : a k.castSucc < v) : u < v :=
  (hu.trans_le (ha (Fin.succ_le_castSucc_iff.mpr hik))).trans hv

/-- Distinct successive cells of a sequence monotone up to `n` cannot contain the same point.
Repeated entries of the sequence are allowed. -/
theorem _root_.MonotoneOn.notMem_Ioc_of_mem_Ioc_of_ne {α : Type*} [Preorder α] {τ : ℕ → α}
    {n i j : ℕ} {t : α} (hτ : MonotoneOn τ (Iic n)) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (ht : t ∈ Ioc (τ j) (τ (j + 1))) : t ∉ Ioc (τ i) (τ (i + 1)) := by
  intro hit
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact (hit.2.trans (hτ (hij.trans hj) hj.le hij)).not_gt ht.1
  · exact (ht.2.trans (hτ (hij.trans hi) hi.le hij)).not_gt hit.1

/-- The cells `(τ k, τ (k + 1)]` of a finite monotone subdivision are pairwise disjoint. -/
theorem _root_.Monotone.pairwise_disjoint_on_Ioc_castSucc_succ {β : Type*} [Preorder β] {N : ℕ}
    {τ : Fin (N + 1) → β} (hτ : Monotone τ) :
    Pairwise (Function.onFun Disjoint fun k : Fin N ↦ Ioc (τ k.castSucc) (τ k.succ)) :=
  (pairwise_disjoint_on _).2 fun _ _ hij ↦
    Ioc_disjoint_Ioc_of_le (hτ (Fin.succ_le_castSucc_iff.2 hij))

/-- For a sequence monotone up to `n`, a nonempty cell `(τ k, τ (k + 1)]` with `k < n` determines
its index `k`. -/
theorem _root_.MonotoneOn.injOn_prodMk_succ {α : Type*} [Preorder α] {τ : ℕ → α} {n : ℕ}
    (hτ : MonotoneOn τ (Iic n)) :
    InjOn (fun k ↦ (τ k, τ (k + 1))) {k | k < n ∧ τ k < τ (k + 1)} := by
  rintro i ⟨hi, hi'⟩ j ⟨hj, -⟩ hij
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hij
  by_contra hne
  -- the right endpoint of the common cell would lie in two distinct cells
  exact hτ.notMem_Ioc_of_mem_Ioc_of_ne hj hi (Ne.symm hne) ⟨hi', le_rfl⟩ ⟨h₁ ▸ hi', h₂.le⟩

/-- A point of `(τ 0, τ n]` lies in exactly one successive cell `(τ i, τ (i + 1)]`, `i < n`, of a
sequence monotone up to `n`. -/
theorem _root_.MonotoneOn.card_filter_range_mem_Ioc_eq_one {α : Type*} [LinearOrder α]
    {τ : ℕ → α} {n : ℕ} {t : α} (hτ : MonotoneOn τ (Iic n)) (ht : t ∈ Ioc (τ 0) (τ n)) :
    ((Finset.range n).filter fun i ↦ t ∈ Ioc (τ i) (τ (i + 1))).card = 1 := by
  obtain ⟨j, hj, htj⟩ := exists_lt_mem_Ioc_of_mem_Ioc ht
  refine Finset.card_eq_one.2 ⟨j, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, htj⟩, fun i hi ↦ ?_⟩⟩
  obtain ⟨hi, hti⟩ := Finset.mem_filter.1 hi
  by_contra hij
  exact hτ.notMem_Ioc_of_mem_Ioc_of_ne (Finset.mem_range.1 hi) hj hij htj hti

/-- A finite product over points of `(τ 0, τ n]` splits along the successive cells
`(τ i, τ (i + 1)]`, `i < n`, of a sequence monotone up to `n`. -/
@[to_additive /-- A finite sum over points of `(τ 0, τ n]` splits along the successive cells
`(τ i, τ (i + 1)]`, `i < n`, of a sequence monotone up to `n`. -/]
theorem _root_.MonotoneOn.prod_eq_prod_range_prod_filter_mem_Ioc {α M : Type*} [LinearOrder α]
    [CommMonoid M] {τ : ℕ → α} {n : ℕ} (hτ : MonotoneOn τ (Iic n)) {s : Finset α}
    (hs : ∀ x ∈ s, x ∈ Ioc (τ 0) (τ n)) (f : α → M) :
    ∏ x ∈ s, f x = ∏ i ∈ Finset.range n, ∏ x ∈ s.filter (· ∈ Ioc (τ i) (τ (i + 1))), f x := by
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [← Finset.prod_filter, Finset.prod_const, hτ.card_filter_range_mem_Ioc_eq_one (hs x hx),
    pow_one]

/-- In a product over the cells of a sequence monotone up to `n`, the cells which begin at an upper
bound `t` of its terms are reduced to the point `t`. They can be left out if their factor
`g t t` is `1`. -/
@[to_additive /-- In a sum over the cells of a sequence monotone up to `n`, the cells which begin at
an upper bound `t` of its terms are reduced to the point `t`. They can be left out if their summand
`g t t` is `0`. -/]
theorem _root_.MonotoneOn.prod_filter_lt_eq_prod_range {α M : Type*} [LinearOrder α]
    [CommMonoid M] {τ : ℕ → α} {n : ℕ} (hτ : MonotoneOn τ (Iic n)) {t : α} (ht : τ n ≤ t)
    {g : α → α → M} (hg : g t t = 1) :
    ∏ i ∈ Finset.range n with τ i < t, g (τ i) (τ (i + 1)) =
      ∏ i ∈ Finset.range n, g (τ i) (τ (i + 1)) := by
  refine Finset.prod_filter_of_ne fun i hi hne ↦ ?_
  have hin := Finset.mem_range.1 hi
  have hle {j : ℕ} (hj : j ≤ n) : τ j ≤ t := (hτ hj self_mem_Iic hj).trans ht
  refine (hle hin.le).lt_of_ne fun h ↦ hne ?_
  rw [(hle hin).antisymm (h.symm.trans_le (hτ hin.le hin i.le_succ)), h, hg]

/-- A point `t` of `(τ 0, τ n]` lies in exactly one cell `(τ i, τ (i + 1)]` of a sequence `τ`
monotone up to `n`, so that a function which is constant on the cells takes at `t` the value given
by that cell. -/
theorem _root_.MonotoneOn.exists_mem_Ioc_sum_indicator_eq {α M : Type*} [LinearOrder α]
    [AddCommMonoid M] {τ : ℕ → α} {n : ℕ} (hτ : MonotoneOn τ (Iic n)) (y : ℕ → M) {t : α}
    (ht : t ∈ Ioc (τ 0) (τ n)) :
    ∃ i < n, t ∈ Ioc (τ i) (τ (i + 1)) ∧
      ∑ j ∈ Finset.range n, (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ y j) t = y i := by
  obtain ⟨i, hin, hi⟩ := exists_lt_mem_Ioc_of_mem_Ioc ht
  refine ⟨i, hin, hi, ?_⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hin) fun j hj hji ↦
    indicator_of_notMem (hτ.notMem_Ioc_of_mem_Ioc_of_ne (Finset.mem_range.1 hj) hin hji hi) _,
    indicator_of_mem hi]

/-- If `g x₁ x₂` is additive over adjacent subintervals of `[τ 0, τ n]`, then its value at the
endpoints is the sum of its values over the cells of the sequence `τ` monotone up to `n`. -/
theorem _root_.MonotoneOn.sum_range_eq_of_forall_add_eq {α M : Type*} [Preorder α]
    [AddCancelCommMonoid M] {τ : ℕ → α} {n : ℕ} (hτ : MonotoneOn τ (Iic n)) {g : α → α → M}
    (hg : ∀ x ∈ Icc (τ 0) (τ n), ∀ z ∈ Icc (τ 0) (τ n), ∀ y ∈ Icc x z, g x y + g y z = g x z) :
    ∑ i ∈ Finset.range n, g (τ i) (τ (i + 1)) = g (τ 0) (τ n) := by
  have hle {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : τ i ≤ τ j := hτ (hij.trans hj) hj hij
  have h0 : τ 0 ∈ Icc (τ 0) (τ n) := ⟨le_rfl, hle n.zero_le le_rfl⟩
  refine Finset.sum_range_induction _ (fun k ↦ g (τ 0) (τ k))
    (add_eq_left.mp (hg _ h0 _ h0 _ ⟨le_rfl, le_rfl⟩)) n fun k hk ↦ ?_
  exact (hg _ h0 _ ⟨hle (Nat.zero_le _) hk, hle hk le_rfl⟩ _
    ⟨hle k.zero_le hk.le, hle k.le_succ hk⟩).symm

/-- For a monotone sequence `τ`, each point lies in at most `k + 1` of the intervals
`[τ j, τ (j + k + 1))`: two such intervals containing a point have indices at most `k` apart. -/
theorem _root_.Monotone.encard_setOf_mem_Ico_le {α : Type*} [Preorder α] {τ : ℕ → α}
    (hτ : Monotone τ) (k : ℕ) (x : α) : {j | x ∈ Ico (τ j) (τ (j + k + 1))}.encard ≤ k + 1 := by
  set S := {j | x ∈ Ico (τ j) (τ (j + k + 1))}
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  have hsub : S ⊆ Icc (sInf S) (sInf S + k) := fun j hj ↦ by
    refine ⟨Nat.sInf_le hj, not_lt.1 fun hlt ↦ ?_⟩
    exact lt_irrefl _ (((hτ (by omega : sInf S + k + 1 ≤ j)).trans hj.1).trans_lt
      (Nat.sInf_mem h).2)
  refine (encard_le_encard hsub).trans_eq ?_
  rw [← Finset.coe_Icc, encard_coe_eq_coe_finsetCard, Nat.card_Icc,
    show sInf S + k + 1 - sInf S = k + 1 by omega, Nat.cast_add_one]

/-- If `s 0 ≤ c < d ≤ s (Fin.last N)` and no point of the family `s` lies strictly between `c` and
`d`, then `[c, d]` lies in a single cell `[s i.castSucc, s i.succ]`. -/
theorem exists_Icc_subset_Icc_castSucc_succ {α : Type*} [LinearOrder α] {N : ℕ}
    {s : Fin (N + 1) → α} {c d : α} (h0 : s 0 ≤ c) (hcd : c < d) (hlast : d ≤ s (Fin.last N))
    (hdisj : ∀ i, s i ∉ Ioo c d) :
    ∃ i : Fin N, Icc c d ⊆ Icc (s i.castSucc) (s i.succ) := by
  -- The cell starts at the last point of the family at or below `c`.
  let S := Finset.univ.filter fun j : Fin (N + 1) ↦ s j ≤ c
  have hS : S.Nonempty := ⟨0, by simp [S, h0]⟩
  set j := S.max' hS
  have hj : s j ≤ c := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have hjmax : ∀ k, s k ≤ c → k ≤ j := fun k hk ↦ S.le_max' k (by simp [S, hk])
  have hjlast : j ≠ Fin.last N := by
    intro h
    rw [h] at hj
    exact lt_irrefl d (hlast.trans_lt (hj.trans_lt hcd))
  have hci : c < s (j.castPred hjlast).succ := by
    by_contra! h
    have hlt : (j.castPred hjlast).castSucc < (j.castPred hjlast).succ := Fin.castSucc_lt_succ
    rw [Fin.castSucc_castPred] at hlt
    exact (hjmax _ h).not_gt hlt
  have hhi : d ≤ s (j.castPred hjlast).succ := by
    by_contra! h
    exact hdisj _ ⟨hci, h⟩
  refine ⟨j.castPred hjlast, fun t ht ↦ ⟨?_, ht.2.trans hhi⟩⟩
  rw [Fin.castSucc_castPred]
  exact hj.trans ht.1

/-- A family `s : Fin (N + 1) → α` from `a` to `b ≠ a` has at least one cell, that is `N ≠ 0`. -/
theorem ne_zero_of_map_zero_of_map_last {α : Type*} {a b : α} {N : ℕ} {s : Fin (N + 1) → α}
    (hab : a ≠ b) (ha : s 0 = a) (hb : s (Fin.last N) = b) : N ≠ 0 := by
  rintro rfl
  exact hab (ha.symm.trans hb)

/-- Every point of `[a, b]` lies in a cell `[s i.castSucc, s i.succ]` of a family `s` from `a` to
`b ≠ a`. No monotonicity of `s` is needed. -/
theorem exists_mem_Icc_castSucc_succ_of_map_zero_of_map_last {α : Type*} [LinearOrder α]
    {a b x : α} {N : ℕ} {s : Fin (N + 1) → α} (hab : a ≠ b) (ha : s 0 = a)
    (hb : s (Fin.last N) = b) (hx : x ∈ Icc a b) :
    ∃ i : Fin N, x ∈ Icc (s i.castSucc) (s i.succ) :=
  exists_mem_Icc_castSucc_succ s (ne_zero_of_map_zero_of_map_last hab ha hb) (ha ▸ hb ▸ hx)

/-- For a monotone family with at least one cell, a point lies between the first and last entries
exactly when it lies in one of the successive closed cells. -/
theorem _root_.Monotone.mem_Icc_iff_exists_mem_Icc_castSucc_succ {α : Type*} [LinearOrder α]
    {x : α} {N : ℕ} {s : Fin (N + 1) → α} (hs : Monotone s) (hN : N ≠ 0) :
    x ∈ Icc (s 0) (s (Fin.last N)) ↔ ∃ i : Fin N, x ∈ Icc (s i.castSucc) (s i.succ) :=
  ⟨exists_mem_Icc_castSucc_succ s hN, fun ⟨i, hi⟩ ↦ hs.Icc_castSucc_succ_subset i hi⟩

/-- A bound for the cell widths of a mesh of a nondegenerate interval is nonnegative: there is at
least one cell. -/
theorem nonneg_of_forall_succ_sub_castSucc_le {α : Type*} [AddGroup α] [LinearOrder α]
    [AddRightMono α] {a b h : α} {N : ℕ} {t : Fin (N + 1) → α}
    (hab : a < b) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b)
    (hh : ∀ i : Fin N, t i.succ - t i.castSucc ≤ h) : 0 ≤ h := by
  obtain ⟨i, hi₁, hi₂⟩ := exists_mem_Icc_castSucc_succ_of_map_zero_of_map_last hab.ne ht0 ht1
    (left_mem_Icc.2 hab.le)
  exact (sub_nonneg.2 (hi₁.trans hi₂)).trans (hh i)

/-- Every point of a monotone subdivision `s` from `a` to `b` lies in `[a, b]`. -/
theorem _root_.Monotone.mem_Icc_of_map_zero_of_map_last {α : Type*} [Preorder α]
    {a b : α} {N : ℕ} {s : Fin (N + 1) → α} (hs : Monotone s) (ha : s 0 = a)
    (hb : s (Fin.last N) = b) (i : Fin (N + 1)) : s i ∈ Icc a b :=
  ha ▸ hb ▸ ⟨hs (Fin.zero_le _), hs (Fin.le_last _)⟩

/-- Every point of a monotone subdivision `s` from `a` to `b` lies in `uIcc a b`. -/
theorem _root_.Monotone.mem_uIcc_of_map_zero_of_map_last {α : Type*} [Lattice α]
    {a b : α} {N : ℕ} {s : Fin (N + 1) → α} (hs : Monotone s) (ha : s 0 = a)
    (hb : s (Fin.last N) = b) (i : Fin (N + 1)) : s i ∈ uIcc a b :=
  Icc_subset_uIcc (hs.mem_Icc_of_map_zero_of_map_last ha hb i)

/-- If a sequence `τ` is monotone up to `n`, with `τ 0 = a` and `τ n = b`, then `τ i` lies in
`[a, b]` for every `i ≤ n`. The later entries of the sequence are arbitrary. -/
theorem _root_.MonotoneOn.mem_Icc_of_map_zero_of_map_last {α : Type*} [Preorder α]
    {a b : α} {τ : ℕ → α} {n i : ℕ} (hτ : MonotoneOn τ (Iic n)) (ha : τ 0 = a) (hb : τ n = b)
    (hi : i ≤ n) : τ i ∈ Icc a b :=
  ha ▸ hb ▸ ⟨hτ (mem_Iic.2 n.zero_le) (mem_Iic.2 hi) i.zero_le, hτ (mem_Iic.2 hi) self_mem_Iic hi⟩

end TauCeti
