/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Fin.Basic
public import TauCeti.Combinatorics.Optimization.ListSchedule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Bin packings and the factor-two bound

Items `i` with sizes `s i` are placed into finitely many bins of capacity `1` by an assignment `f`,
so that every bin `b` has `load s f b ≤ 1`. No sign condition on the sizes is needed for the main
bounds.

When `k ≥ 2` bins are ordered as `Fin k` and every pair of consecutive bins has combined load
strictly greater than `1`, every bin has positive load and `⌊k / 2⌋ < ∑ i, s i`. Consequently, for
a nonempty family of items, `k + 1 ≤ 2 * k'` for every packing `g` of the same items into `k'` bins
of capacity `1`. This applies in particular when no two bins can be merged, and for nonnegative
sizes when bins are numbered in the order they are opened and each new bin is opened only for an
item that does not fit into the previous bin.

When no two distinct bins of an arbitrary finite bin type `κ` have combined load at most `1`, the
strictly stronger total-size bound `card κ < 2 * ∑ i, s i` holds for `2 ≤ card κ` without assuming
the bins of `f` respect capacity `1`, giving `card κ + 1 ≤ 2 * card κ'` against every valid
packing into `κ'`.

The bound `k + 1 ≤ 2 * k'` is exact for every `k' ≥ 1`: taking `k' * (2 * k' - 1)` items of size
`1 / (2 * k' - 1)`, placing `k'` items in each of `2 * k' - 1` bins gives pairwise load sums
`2 * k' / (2 * k' - 1) > 1`, while placing `2 * k' - 1` items in each of `k'` bins fills every bin
to `1`, which is best possible.

## Main definitions

* `TauCeti.binPackingTightSize k'`: the tightness family of `k' * (2 * k' - 1)` items indexed by
  `Fin k' × Fin (2 * k' - 1)`, each of size `1 / (2 * k' - 1)`.

## Main statements

* `TauCeti.sum_le_card_of_load_le_one`: if every bin of `g` has load at most `1`, the total size
  is at most the number of bins.
* `TauCeti.load_pos_of_adjacent_load`: if `k ≥ 2`, every bin has load at most `1`, and consecutive
  bins have combined load greater than `1`, then every bin has positive load.
* `TauCeti.div_two_lt_sum_of_adjacent_load`: under the same hypotheses, `⌊k / 2⌋ < ∑ i, s i`.
* `TauCeti.succ_le_two_mul_of_adjacent_load`: for a nonempty family of items, `k + 1 ≤ 2 * k'`
  against every packing into `k'` bins of capacity `1`.
* `TauCeti.card_lt_two_mul_sum_of_pairwise_load`: if `2 ≤ card κ` and every two distinct bins of
  `f` have combined load greater than `1`, then `card κ < 2 * ∑ i, s i`.
* `TauCeti.card_succ_le_two_mul_card_of_pairwise_load`,
  `TauCeti.succ_le_two_mul_of_pairwise_load`: the unordered-pair bound `card κ + 1 ≤ 2 * card κ'`
  without assuming a capacity bound on `f`.
* `TauCeti.succ_le_two_mul_of_open_adjacent`, `TauCeti.pairwise_load_of_open_lt`: item-by-item
  opening criteria for nonnegative sizes.
* `TauCeti.exists_tight_binPacking`, `TauCeti.le_card_of_load_binPackingTightSize_le_one`:
  attainment of `k + 1 = 2 * k'` for every `k' ≥ 1` with `k'` optimal.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Section 3.3.
-/

public section

open Finset

namespace TauCeti

variable {ι κ κ' R : Type*}

section Capacity

/-- Placing each item in its own bin gives bin `i` load `s i`. -/
@[simp]
theorem load_id [Fintype ι] [DecidableEq ι] [AddCommMonoid R] (s : ι → R) (i : ι) :
    load s id i = s i := by
  simp [load_def, sum_filter]

/-- If every bin has load at most `1`, the total size of the items is at most the number of
bins. -/
theorem sum_le_card_of_load_le_one [Fintype ι] [Fintype κ] [DecidableEq κ]
    [AddCommMonoidWithOne R] [PartialOrder R] [IsOrderedAddMonoid R]
    (s : ι → R) {g : ι → κ} (hg : ∀ b, load s g b ≤ 1) :
    ∑ i, s i ≤ Fintype.card κ := by
  rw [← sum_load s g]
  simpa using sum_le_card_nsmul univ (load s g) 1 fun b _ ↦ hg b

private theorem nat_lt_of_cast_lt [AddMonoidWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] {a b : ℕ} (h : (a : R) < (b : R)) : a < b :=
  lt_of_not_ge fun hba ↦ not_le_of_gt h (Nat.mono_cast hba)

private theorem sum_range_two_mul [AddCommMonoid R] (g : ℕ → R) (m : ℕ) :
    ∑ i ∈ range (2 * m), g i = ∑ j ∈ range m, (g (2 * j) + g (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

end Capacity

section Adjacent

variable [Fintype ι] [AddCommMonoidWithOne R] [PartialOrder R] [IsOrderedCancelAddMonoid R]

/-- If `k ≥ 2`, every bin of `f` has load at most `1`, and consecutive bins have combined load
strictly greater than `1`, then every bin has positive load. -/
theorem load_pos_of_adjacent_load (s : ι → R) {k : ℕ} (hk : 2 ≤ k) {f : ι → Fin k}
    (hf : ∀ b, load s f b ≤ 1)
    (hadj : ∀ b b' : Fin k, (b : ℕ) + 1 = b' → 1 < load s f b + load s f b') (b : Fin k) :
    0 < load s f b := by
  by_cases h : (b : ℕ) + 1 < k
  · let b' : Fin k := ⟨(b : ℕ) + 1, h⟩
    have hlt : 0 + load s f b' < load s f b + load s f b' := by
      rw [zero_add]
      exact (hf b').trans_lt (hadj b b' rfl)
    exact lt_of_add_lt_add_right hlt
  · let b₀ : Fin k := ⟨(b : ℕ) - 1, by omega⟩
    have hlt : load s f b₀ + 0 < load s f b₀ + load s f b := by
      rw [add_zero]
      exact (hf b₀).trans_lt (hadj b₀ b (by simp [b₀]; omega))
    exact lt_of_add_lt_add_left hlt

/-- Pairing consecutive bins: if `k ≥ 2`, every bin has nonnegative load, and consecutive bins have
combined load strictly greater than `1`, then `⌊k / 2⌋ < ∑ i, s i`. -/
theorem div_two_lt_sum_of_adjacent_load_of_load_nonneg (s : ι → R) {k : ℕ} (hk : 2 ≤ k)
    {f : ι → Fin k} (hnonneg : ∀ b, 0 ≤ load s f b)
    (hadj : ∀ b b' : Fin k, (b : ℕ) + 1 = b' → 1 < load s f b + load s f b') :
    ((k / 2 : ℕ) : R) < ∑ i, s i := by
  let L : ℕ → R := fun n ↦ if h : n < k then load s f ⟨n, h⟩ else 0
  have hsum : ∑ i, s i = ∑ n ∈ range k, L n := by
    rw [← sum_load s f, ← Fin.sum_univ_eq_sum_range L k]
    exact sum_congr rfl fun b _ ↦ by simp [L]
  have hpair : ((k / 2 : ℕ) : R) < ∑ n ∈ range (2 * (k / 2)), L n := by
    rw [sum_range_two_mul]
    have hne : (range (k / 2)).Nonempty := nonempty_range_iff.2 (by omega)
    calc ((k / 2 : ℕ) : R) = ∑ _j ∈ range (k / 2), (1 : R) := by simp
      _ < ∑ j ∈ range (k / 2), (L (2 * j) + L (2 * j + 1)) := by
        refine sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
        have hj' : j < k / 2 := mem_range.1 hj
        have h1 : 2 * j < k := by omega
        have h2 : 2 * j + 1 < k := by omega
        simpa [L, h1, h2] using hadj ⟨2 * j, h1⟩ ⟨2 * j + 1, h2⟩ rfl
  rw [hsum]
  rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
  · have hkm : k / 2 = m := by omega
    rw [hkm] at hpair ⊢
    rwa [← hm] at hpair
  · have hkm : k / 2 = m := by omega
    rw [hkm] at hpair ⊢
    have hlast : 0 ≤ L (2 * m) := by
      have hlt : 2 * m < k := by omega
      simpa [L, hlt] using hnonneg ⟨2 * m, hlt⟩
    rw [hm, sum_range_succ]
    exact hpair.trans_le (le_add_of_nonneg_right hlast)

/-- If `k ≥ 2`, every bin of `f` has load at most `1`, and consecutive bins have combined load
strictly greater than `1`, then `⌊k / 2⌋ < ∑ i, s i`. -/
theorem div_two_lt_sum_of_adjacent_load (s : ι → R) {k : ℕ} (hk : 2 ≤ k) {f : ι → Fin k}
    (hf : ∀ b, load s f b ≤ 1)
    (hadj : ∀ b b' : Fin k, (b : ℕ) + 1 = b' → 1 < load s f b + load s f b') :
    ((k / 2 : ℕ) : R) < ∑ i, s i :=
  div_two_lt_sum_of_adjacent_load_of_load_nonneg s hk
    (fun b ↦ (load_pos_of_adjacent_load s hk hf hadj b).le) hadj

/-- Generalized consecutive-bin bound against any finite bin type `κ'`: when every bin of `f` has
nonnegative load and consecutive bins have combined load greater than `1`, `k + 1 ≤ 2 * card κ'`. -/
theorem succ_le_two_mul_card_of_adjacent_load_of_load_nonneg [Nonempty ι] [Fintype κ']
    [DecidableEq κ'] [ZeroLEOneClass R] (s : ι → R) {k : ℕ} {f : ι → Fin k}
    (hnonneg : ∀ b, 0 ≤ load s f b)
    (hadj : ∀ b b' : Fin k, (b : ℕ) + 1 = b' → 1 < load s f b + load s f b')
    {g : ι → κ'} (hg : ∀ b, load s g b ≤ 1) : k + 1 ≤ 2 * Fintype.card κ' := by
  by_cases hk : 2 ≤ k
  · have hlt : ((k / 2 : ℕ) : R) < Fintype.card κ' :=
      (div_two_lt_sum_of_adjacent_load_of_load_nonneg s hk hnonneg hadj).trans_le
        (sum_le_card_of_load_le_one s hg)
    have hnat : k / 2 < Fintype.card κ' := nat_lt_of_cast_lt hlt
    omega
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have hpos : 0 < Fintype.card κ' := Fintype.card_pos_iff.2 ⟨g i⟩
    omega

/-- Generalized consecutive-bin bound against any finite bin type `κ'`: if a packing of a nonempty
family of items into `k` bins of capacity `1` has no two consecutive bins whose contents fit into
one bin, then `k + 1 ≤ 2 * card κ'` for every packing `g : ι → κ'` of capacity `1`. -/
theorem succ_le_two_mul_card_of_adjacent_load [Nonempty ι] [Fintype κ'] [DecidableEq κ']
    [ZeroLEOneClass R] (s : ι → R) {k : ℕ} {f : ι → Fin k} (hf : ∀ b, load s f b ≤ 1)
    (hadj : ∀ b b' : Fin k, (b : ℕ) + 1 = b' → 1 < load s f b + load s f b')
    {g : ι → κ'} (hg : ∀ b, load s g b ≤ 1) : k + 1 ≤ 2 * Fintype.card κ' := by
  by_cases hk : 2 ≤ k
  · exact succ_le_two_mul_card_of_adjacent_load_of_load_nonneg s
      (fun b ↦ (load_pos_of_adjacent_load s hk hf hadj b).le) hadj hg
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have hpos : 0 < Fintype.card κ' := Fintype.card_pos_iff.2 ⟨g i⟩
    omega

/-- If a packing of a nonempty family of items into `k` bins of capacity `1` has no two
consecutive bins whose contents fit into one bin, then `k + 1 ≤ 2 * k'` for every packing of the
same items into `k'` bins of capacity `1`. No sign condition on the sizes is needed. -/
theorem succ_le_two_mul_of_adjacent_load [Nonempty ι] [ZeroLEOneClass R] (s : ι → R) {k k' : ℕ}
    {f : ι → Fin k} (hf : ∀ b, load s f b ≤ 1)
    (hadj : ∀ b b' : Fin k, (b : ℕ) + 1 = b' → 1 < load s f b + load s f b')
    {g : ι → Fin k'} (hg : ∀ b, load s g b ≤ 1) : k + 1 ≤ 2 * k' := by
  simpa only [Fintype.card_fin] using succ_le_two_mul_card_of_adjacent_load s hf hadj hg

/-- For nonnegative item sizes, the consecutive-bin bound `k + 1 ≤ 2 * k'` holds without assuming
that the bins of `f` satisfy the capacity bound `1`. -/
theorem succ_le_two_mul_of_adjacent_load_of_nonneg [Nonempty ι] [ZeroLEOneClass R] {s : ι → R}
    (hs : ∀ i, 0 ≤ s i) {k k' : ℕ} {f : ι → Fin k}
    (hadj : ∀ b b' : Fin k, (b : ℕ) + 1 = b' → 1 < load s f b + load s f b')
    {g : ι → Fin k'} (hg : ∀ b, load s g b ≤ 1) : k + 1 ≤ 2 * k' := by
  simpa only [Fintype.card_fin] using
    succ_le_two_mul_card_of_adjacent_load_of_load_nonneg s (fun b ↦ load_nonneg hs f b) hadj hg

end Adjacent

section Pairwise

private theorem sum_erase_add [Fintype κ] [DecidableEq κ] [AddCommMonoid R] (L : κ → R) :
    ∑ b₁ : κ, ∑ b₂ ∈ univ.erase b₁, (L b₁ + L b₂) =
      (Fintype.card κ - 1) • (2 • ∑ b : κ, L b) := by
  have hcard : ∀ b : κ, #(univ.erase b) = Fintype.card κ - 1 := fun b ↦ by
    rw [card_erase_of_mem (mem_univ b), card_univ]
  have h1 : ∑ b₁ : κ, ∑ _b₂ ∈ univ.erase b₁, L b₁ = (Fintype.card κ - 1) • ∑ b : κ, L b := by
    simp [hcard, Finset.sum_nsmul]
  have h2 : ∑ b₁ : κ, ∑ b₂ ∈ univ.erase b₁, L b₂ = (Fintype.card κ - 1) • ∑ b : κ, L b := by
    calc ∑ b₁ : κ, ∑ b₂ ∈ univ.erase b₁, L b₂
        = ∑ b₁ : κ, ∑ b₂ : κ, if b₂ ≠ b₁ then L b₂ else 0 := by
          refine sum_congr rfl fun b₁ _ ↦ ?_
          rw [← sum_filter, filter_ne']
      _ = ∑ b₂ : κ, ∑ b₁ : κ, if b₂ ≠ b₁ then L b₂ else 0 := sum_comm
      _ = ∑ b₂ : κ, ∑ _b₁ ∈ univ.erase b₂, L b₂ := by
          refine sum_congr rfl fun b₂ _ ↦ ?_
          rw [← sum_filter, filter_congr fun b₁ _ ↦ ne_comm, filter_ne']
      _ = (Fintype.card κ - 1) • ∑ b : κ, L b := by simp [hcard, Finset.sum_nsmul]
  simp_rw [sum_add_distrib]
  rw [h1, h2, ← nsmul_add, two_nsmul]

private theorem sum_erase_one [Fintype κ] [DecidableEq κ] [AddCommMonoidWithOne R] :
    ∑ b₁ : κ, ∑ _b₂ ∈ univ.erase b₁, (1 : R) = (Fintype.card κ - 1) • (Fintype.card κ : R) := by
  have hcard : ∀ b : κ, #(univ.erase b) = Fintype.card κ - 1 := fun b ↦ by
    rw [card_erase_of_mem (mem_univ b), card_univ]
  simp only [sum_const, hcard, card_univ, nsmul_one]
  rw [← nsmul_one, ← mul_nsmul, Nat.mul_comm, mul_nsmul, nsmul_one]

/-- Unordered-pair total-size bound (Any-Fit / First-Fit / Best-Fit property): if `2 ≤ card κ` and
no two distinct bins of `f : ι → κ` have combined load at most `1`, then `card κ < 2 * ∑ i, s i`.
Neither a capacity bound on `f` nor a sign condition on `s` is needed. -/
theorem card_lt_two_mul_sum_of_pairwise_load [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Semiring R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (s : ι → R) {f : ι → κ} (hk : 2 ≤ Fintype.card κ)
    (hpair : ∀ b₁ b₂ : κ, b₁ ≠ b₂ → 1 < load s f b₁ + load s f b₂) :
    (Fintype.card κ : R) < 2 * ∑ i, s i := by
  have hne : (univ : Finset κ).Nonempty :=
    univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (by omega))
  have herase : ∀ b₁ : κ, (univ.erase b₁).Nonempty := fun b₁ ↦ by
    rw [← card_pos, card_erase_of_mem (mem_univ b₁), card_univ]
    omega
  have hlt : ∑ b₁ : κ, ∑ _b₂ ∈ univ.erase b₁, (1 : R) <
      ∑ b₁ : κ, ∑ b₂ ∈ univ.erase b₁, (load s f b₁ + load s f b₂) :=
    sum_lt_sum_of_nonempty hne fun b₁ _ ↦
      sum_lt_sum_of_nonempty (herase b₁) fun b₂ hb₂ ↦
        hpair b₁ b₂ (ne_of_mem_erase hb₂).symm
  rw [sum_erase_one, sum_erase_add, sum_load] at hlt
  have hnsmul : (Fintype.card κ : R) < 2 • ∑ i, s i :=
    lt_of_not_ge fun hle ↦ not_le_of_gt hlt (nsmul_le_nsmul_right hle _)
  rwa [two_nsmul, ← two_mul] at hnsmul

/-- Unordered-pair bin-count bound for arbitrary finite bin types: if no two distinct bins of
`f : ι → κ` have combined load at most `1`, then `card κ + 1 ≤ 2 * card κ'` against every capacity-1
packing `g : ι → κ'`. Neither a capacity bound on `f` nor a sign condition on `s` is needed. -/
theorem card_succ_le_two_mul_card_of_pairwise_load [Fintype ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    [Semiring R] [LinearOrder R] [IsOrderedCancelAddMonoid R] [ZeroLEOneClass R]
    (s : ι → R) {f : ι → κ} (hpair : ∀ b₁ b₂ : κ, b₁ ≠ b₂ → 1 < load s f b₁ + load s f b₂)
    {g : ι → κ'} (hg : ∀ b, load s g b ≤ 1) :
    Fintype.card κ + 1 ≤ 2 * Fintype.card κ' := by
  by_cases hk : 2 ≤ Fintype.card κ
  · have hlt : (Fintype.card κ : R) < ((2 * Fintype.card κ' : ℕ) : R) := by
      calc (Fintype.card κ : R) < 2 * ∑ i, s i :=
            card_lt_two_mul_sum_of_pairwise_load s hk hpair
        _ ≤ 2 * (Fintype.card κ' : R) := by
            rw [two_mul, two_mul]
            exact add_le_add (sum_le_card_of_load_le_one s hg) (sum_le_card_of_load_le_one s hg)
        _ = ((2 * Fintype.card κ' : ℕ) : R) := by push_cast; rfl
    exact Nat.succ_le_of_lt (nat_lt_of_cast_lt hlt)
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have hpos : 0 < Fintype.card κ' := Fintype.card_pos_iff.2 ⟨g i⟩
    omega

/-- Unordered-pair bin-count bound on `Fin k` and `Fin k'`: if no two distinct bins of `f` have
combined load at most `1`, then `k + 1 ≤ 2 * k'` for every capacity-1 packing `g` into `k'` bins.
Neither a capacity bound on `f` nor a sign condition on `s` is needed. -/
theorem succ_le_two_mul_of_pairwise_load [Fintype ι] [Nonempty ι]
    [Semiring R] [LinearOrder R] [IsOrderedCancelAddMonoid R] [ZeroLEOneClass R]
    (s : ι → R) {k k' : ℕ} {f : ι → Fin k}
    (hpair : ∀ b₁ b₂ : Fin k, b₁ ≠ b₂ → 1 < load s f b₁ + load s f b₂)
    {g : ι → Fin k'} (hg : ∀ b, load s g b ≤ 1) : k + 1 ≤ 2 * k' := by
  simpa only [Fintype.card_fin] using card_succ_le_two_mul_card_of_pairwise_load s hpair hg

end Pairwise

section Online

variable [LinearOrder ι] [Fintype ι]

/-- Item-by-item opening step: for nonnegative item sizes, if some item `i` placed in bin `b'`
did not fit together with the earlier items in bin `b`, then bins `b` and `b'` have combined load
strictly greater than `1`. -/
theorem lt_load_add_load_of_exists_lt_sum_add [DecidableEq κ]
    [AddCommMonoidWithOne R] [PartialOrder R] [IsOrderedAddMonoid R]
    {s : ι → R} (hs : ∀ i, 0 ≤ s i) {f : ι → κ} {b b' : κ}
    (h : ∃ i, f i = b' ∧ 1 < (∑ j with j < i ∧ f j = b, s j) + s i) :
    1 < load s f b + load s f b' := by
  obtain ⟨i, rfl, hi⟩ := h
  have hprev : ∑ j with j < i ∧ f j = b, s j ≤ load s f b := by
    rw [load_def]
    exact sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ hjb ↦ hjb.right)
      fun j _ _ ↦ hs j
  exact hi.trans_le (add_le_add hprev (le_load hs f i))

/-- Item-by-item adjacent opening bound (Next-Fit property): for nonnegative sizes, if each new
bin `b'` is opened for an item that does not fit into the previously opened bin `b`, then
`k + 1 ≤ 2 * k'` against every capacity-1 packing `g` into `k'` bins. -/
theorem succ_le_two_mul_of_open_adjacent [Nonempty ι]
    [AddCommMonoidWithOne R] [PartialOrder R] [IsOrderedCancelAddMonoid R] [ZeroLEOneClass R]
    {s : ι → R} (hs : ∀ i, 0 ≤ s i) {k k' : ℕ} {f : ι → Fin k}
    (hopen : ∀ b b' : Fin k, (b : ℕ) + 1 = b' →
      ∃ i, f i = b' ∧ 1 < (∑ j with j < i ∧ f j = b, s j) + s i)
    {g : ι → Fin k'} (hg : ∀ b, load s g b ≤ 1) : k + 1 ≤ 2 * k' :=
  succ_le_two_mul_of_adjacent_load_of_nonneg hs
    (fun b b' hbb' ↦ lt_load_add_load_of_exists_lt_sum_add hs (hopen b b' hbb')) hg

/-- Item-by-item all-earlier opening criterion (First-Fit / Best-Fit / Any-Fit property): for
nonnegative sizes, if each bin `b'` contains an item that did not fit into any earlier bin `b < b'`,
then every two distinct bins have combined load strictly greater than `1`. -/
theorem pairwise_load_of_open_lt [AddCommMonoidWithOne R] [PartialOrder R] [IsOrderedAddMonoid R]
    {s : ι → R} (hs : ∀ i, 0 ≤ s i) {k : ℕ} {f : ι → Fin k}
    (hopen : ∀ b b' : Fin k, b < b' →
      ∃ i, f i = b' ∧ 1 < (∑ j with j < i ∧ f j = b, s j) + s i)
    {b₁ b₂ : Fin k} (hne : b₁ ≠ b₂) : 1 < load s f b₁ + load s f b₂ := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact lt_load_add_load_of_exists_lt_sum_add hs (hopen b₁ b₂ hlt)
  · rw [add_comm]
    exact lt_load_add_load_of_exists_lt_sum_add hs (hopen b₂ b₁ hlt)

end Online

section Tightness

/-- The tightness family for bin packing: `k' * (2 * k' - 1)` items indexed by
`Fin k' × Fin (2 * k' - 1)`, each of size `1 / (2 * k' - 1)`. -/
def binPackingTightSize [DivisionSemiring R] (k' : ℕ) : Fin k' × Fin (2 * k' - 1) → R :=
  fun _ ↦ 1 / ((2 * k' - 1 : ℕ) : R)

/-- The defining formula of `binPackingTightSize`. -/
theorem binPackingTightSize_apply [DivisionSemiring R] (k' : ℕ)
    (p : Fin k' × Fin (2 * k' - 1)) :
    binPackingTightSize (R := R) k' p = 1 / ((2 * k' - 1 : ℕ) : R) :=
  (rfl)

/-- Every item in the tightness family has nonnegative size. -/
theorem binPackingTightSize_nonneg [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    (k' : ℕ) (p : Fin k' × Fin (2 * k' - 1)) : 0 ≤ binPackingTightSize (R := R) k' p :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- Placing `k'` items of the tightness family in each of `2 * k' - 1` bins via `Prod.snd` gives
every bin load `k' / (2 * k' - 1)`. -/
theorem load_binPackingTightSize_snd [DivisionSemiring R] (k' : ℕ) (b : Fin (2 * k' - 1)) :
    load (binPackingTightSize (R := R) k') Prod.snd b = (k' : R) / ((2 * k' - 1 : ℕ) : R) := by
  rw [load_def, sum_filter, Fintype.sum_prod_type]
  simp [binPackingTightSize_apply, div_eq_mul_inv]

/-- For `k' ≥ 1`, every bin of the `Prod.snd` packing of the tightness family has load at most
`1`. -/
theorem load_binPackingTightSize_snd_le_one [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    {k' : ℕ} (hk' : 1 ≤ k') (b : Fin (2 * k' - 1)) :
    load (binPackingTightSize (R := R) k') Prod.snd b ≤ 1 := by
  rw [load_binPackingTightSize_snd (R := R),
    div_le_one (by exact_mod_cast (by omega : 0 < 2 * k' - 1))]
  exact_mod_cast (by omega : k' ≤ 2 * k' - 1)

/-- For `k' ≥ 1`, any two bins of the `Prod.snd` packing of the tightness family have combined load
strictly greater than `1`. -/
theorem one_lt_load_binPackingTightSize_snd_add [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] {k' : ℕ} (hk' : 1 ≤ k') (b₁ b₂ : Fin (2 * k' - 1)) :
    1 < load (binPackingTightSize (R := R) k') Prod.snd b₁ +
      load (binPackingTightSize (R := R) k') Prod.snd b₂ := by
  have hpos : (0 : R) < ((2 * k' - 1 : ℕ) : R) := by exact_mod_cast (by omega : 0 < 2 * k' - 1)
  rw [load_binPackingTightSize_snd (R := R), load_binPackingTightSize_snd (R := R), ← add_div,
    lt_div_iff₀ hpos, one_mul, ← two_mul]
  exact_mod_cast (by omega : 2 * k' - 1 < 2 * k')

/-- For `k' ≥ 1`, placing `2 * k' - 1` items of the tightness family in each of `k'` bins via
`Prod.fst` fills every bin to load `1`. -/
theorem load_binPackingTightSize_fst [DivisionSemiring R] [CharZero R]
    {k' : ℕ} (hk' : 1 ≤ k') (b : Fin k') :
    load (binPackingTightSize (R := R) k') Prod.fst b = 1 := by
  have hne : ((2 * k' - 1 : ℕ) : R) ≠ 0 := by
    exact_mod_cast (by omega : 2 * k' - 1 ≠ 0)
  rw [load_def, sum_filter, Fintype.sum_prod_type]
  simp [binPackingTightSize_apply, div_eq_mul_inv, hne]

/-- For `k' ≥ 1`, the total size of the tightness family is `k'`. -/
theorem sum_binPackingTightSize [DivisionSemiring R] [CharZero R]
    {k' : ℕ} (hk' : 1 ≤ k') :
    ∑ p : Fin k' × Fin (2 * k' - 1), binPackingTightSize (R := R) k' p = k' := by
  rw [← sum_load (binPackingTightSize (R := R) k') Prod.fst]
  simp [load_binPackingTightSize_fst hk']

/-- For `k' ≥ 1`, every capacity-1 packing of the tightness family uses at least `k'` bins. -/
theorem le_card_of_load_binPackingTightSize_le_one [Fintype κ] [DecidableEq κ]
    [Semifield R] [LinearOrder R] [IsStrictOrderedRing R] {k' : ℕ} (hk' : 1 ≤ k')
    {g : Fin k' × Fin (2 * k' - 1) → κ}
    (hg : ∀ b, load (binPackingTightSize (R := R) k') g b ≤ 1) : k' ≤ Fintype.card κ := by
  have hle : (k' : R) ≤ Fintype.card κ := by
    rw [← sum_binPackingTightSize (R := R) hk']
    exact sum_le_card_of_load_le_one _ hg
  exact_mod_cast hle

/-- *Tightness of the bin-packing bound*: for every `k' ≥ 1`, the tightness family has a capacity-1
packing into `2 * k' - 1` bins in which no two bins can be merged and a capacity-1 packing into
`k'` bins, attaining `(2 * k' - 1) + 1 = 2 * k'`. -/
theorem exists_tight_binPacking [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    {k' : ℕ} (hk' : 1 ≤ k') :
    ∃ (f : Fin k' × Fin (2 * k' - 1) → Fin (2 * k' - 1))
      (g : Fin k' × Fin (2 * k' - 1) → Fin k'),
      (∀ b, load (binPackingTightSize (R := R) k') f b ≤ 1) ∧
      (∀ b₁ b₂, b₁ ≠ b₂ →
        1 < load (binPackingTightSize (R := R) k') f b₁ +
          load (binPackingTightSize (R := R) k') f b₂) ∧
      (∀ b, load (binPackingTightSize (R := R) k') g b ≤ 1) ∧
      (2 * k' - 1) + 1 = 2 * k' :=
  ⟨Prod.snd, Prod.fst, load_binPackingTightSize_snd_le_one hk',
    fun b₁ b₂ _ ↦ one_lt_load_binPackingTightSize_snd_add hk' b₁ b₂,
    fun b ↦ (load_binPackingTightSize_fst hk' b).le, by omega⟩

end Tightness

end TauCeti

end

/-! ### Sharpness and concrete checks -/

section Checks

open TauCeti

-- Tightness family at `k' = 1, 2, 3`, including six items of size `1 / 3` into `3` vs `2` bins.
example :
    (∀ b : Fin 1, load (binPackingTightSize (R := ℚ) 1) Prod.snd b ≤ 1) ∧
    (∀ b : Fin 1, load (binPackingTightSize (R := ℚ) 1) Prod.fst b = 1) ∧
    1 + 1 = 2 * 1 :=
  ⟨load_binPackingTightSize_snd_le_one (k' := 1) (by decide),
    load_binPackingTightSize_fst (k' := 1) (by decide), rfl⟩

example :
    (∀ b : Fin 3, load (binPackingTightSize (R := ℚ) 2) Prod.snd b = 2 / 3) ∧
    (∀ b₁ b₂ : Fin 3, 1 < load (binPackingTightSize (R := ℚ) 2) Prod.snd b₁ +
      load (binPackingTightSize (R := ℚ) 2) Prod.snd b₂) ∧
    (∀ b : Fin 2, load (binPackingTightSize (R := ℚ) 2) Prod.fst b = 1) ∧
    3 + 1 = 2 * 2 :=
  ⟨fun b ↦ by simpa using load_binPackingTightSize_snd (R := ℚ) 2 b,
    one_lt_load_binPackingTightSize_snd_add (k' := 2) (by decide),
    load_binPackingTightSize_fst (k' := 2) (by decide), rfl⟩

example :
    (∀ b : Fin 5, load (binPackingTightSize (R := ℚ) 3) Prod.snd b = 3 / 5) ∧
    (∀ b₁ b₂ : Fin 5, 1 < load (binPackingTightSize (R := ℚ) 3) Prod.snd b₁ +
      load (binPackingTightSize (R := ℚ) 3) Prod.snd b₂) ∧
    (∀ b : Fin 3, load (binPackingTightSize (R := ℚ) 3) Prod.fst b = 1) ∧
    5 + 1 = 2 * 3 :=
  ⟨fun b ↦ by simpa using load_binPackingTightSize_snd (R := ℚ) 3 b,
    one_lt_load_binPackingTightSize_snd_add (k' := 3) (by decide),
    load_binPackingTightSize_fst (k' := 3) (by decide), rfl⟩

-- Sharpness of `[Nonempty ι]`: without items, `k = 1` and `k' = 0` satisfy all other hypotheses
-- while `1 + 1 ≤ 2 * 0` fails.
example :
    let s : Empty → ℚ := Empty.elim
    let f : Empty → Fin 1 := Empty.elim
    let g : Empty → Fin 0 := Empty.elim
    (∀ b, load s f b ≤ 1) ∧
    (∀ b b' : Fin 1, (b : ℕ) + 1 = b' → 1 < load s f b + load s f b') ∧
    (∀ b, load s g b ≤ 1) ∧ ¬ (1 + 1 ≤ 2 * 0) := by
  refine ⟨fun b ↦ by simp, fun b b' h ↦ ?_, fun b ↦ by simp, by omega⟩
  omega

-- Sharpness of `hf : ∀ b, load s f b ≤ 1` for signed sizes: `(-1, 5/2, -1)` in 3 bins has
-- consecutive loads summing to `3/2 > 1` while all three fit in one bin of load `1/2 ≤ 1`.
example :
    let s : Fin 3 → ℚ := ![-1, 5 / 2, -1]
    let f : Fin 3 → Fin 3 := id
    let g : Fin 3 → Fin 1 := fun _ ↦ 0
    (∀ b b' : Fin 3, (b : ℕ) + 1 = b' → 1 < load s f b + load s f b') ∧
    (∀ b, load s g b ≤ 1) ∧ ¬ (3 + 1 ≤ 2 * 1) := by
  refine ⟨fun b b' h ↦ ?_, fun b ↦ ?_, by omega⟩
  · fin_cases b <;> fin_cases b' <;> simp at h ⊢ <;> norm_num
  · fin_cases b
    simp [load_def, Fin.sum_univ_three]
    norm_num

-- Sharpness of `hadj`: empty bins make `k` arbitrarily large with `k' = 1`.
example (k : ℕ) (hk : 2 ≤ k) :
    let s : Fin 1 → ℚ := fun _ ↦ 1 / 2
    let f : Fin 1 → Fin k := fun _ ↦ ⟨0, by omega⟩
    let g : Fin 1 → Fin 1 := fun _ ↦ 0
    (∀ b, load s f b ≤ 1) ∧ (∀ b, load s g b ≤ 1) ∧ ¬ (k + 1 ≤ 2 * 1) := by
  refine ⟨fun b ↦ ?_, fun b ↦ ?_, by omega⟩
  · simp only [load_def, Finset.sum_filter, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    split_ifs <;> norm_num
  · fin_cases b
    simp [load_def]
    norm_num

-- Sharpness of `hg`: dropping the capacity bound on `g` allows packing all `6` items of size `1/3`
-- into `1` bin of load `2` while `f` uses `3` bins.
example :
    let s := binPackingTightSize (R := ℚ) 2
    let f : Fin 2 × Fin 3 → Fin 3 := Prod.snd
    let g : Fin 2 × Fin 3 → Fin 1 := fun _ ↦ 0
    (∀ b, load s f b ≤ 1) ∧
    (∀ b₁ b₂ : Fin 3, b₁ ≠ b₂ → 1 < load s f b₁ + load s f b₂) ∧
    load s g 0 = 2 ∧ ¬ (3 + 1 ≤ 2 * 1) := by
  refine ⟨load_binPackingTightSize_snd_le_one (k' := 2) (by decide),
    fun b₁ b₂ _ ↦ one_lt_load_binPackingTightSize_snd_add (k' := 2) (by decide) b₁ b₂, ?_, by omega⟩
  have hsum : load (binPackingTightSize (R := ℚ) 2) (fun _ ↦ (0 : Fin 1)) 0 =
      ∑ p : Fin 2 × Fin 3, binPackingTightSize (R := ℚ) 2 p := by
    rw [← sum_load (binPackingTightSize (R := ℚ) 2) (fun _ ↦ (0 : Fin 1)), Fin.sum_univ_one]
  rw [hsum, sum_binPackingTightSize (R := ℚ) (by decide)]
  norm_num

-- Sharpness of `2 ≤ k`: for `k = 1` with a negative size, `hf` and `hpair` hold vacuously, yet
-- positivity of loads and `1 < 2 * ∑ s` both fail.
example :
    let s : Fin 1 → ℚ := fun _ ↦ -1
    let f : Fin 1 → Fin 1 := id
    (∀ b, load s f b ≤ 1) ∧
    (∀ b₁ b₂ : Fin 1, b₁ ≠ b₂ → 1 < load s f b₁ + load s f b₂) ∧
    ¬ (0 < load s f 0) ∧ ¬ ((1 : ℚ) < 2 * ∑ i, s i) := by
  refine ⟨fun b ↦ by simp, fun b₁ b₂ h ↦ (h (Subsingleton.elim b₁ b₂)).elim, by simp, ?_⟩
  simp
  norm_num

-- Separation between `hadj` and `hpair`: `(1/4, 9/10, 1/4)` satisfies `hf` and `hadj`, yet
-- `3 < 2 * ∑ s` fails (`2 * ∑ s = 14/5 ≤ 3`), so the stronger sum bound needs pairwise loads.
example :
    let s : Fin 3 → ℚ := ![1 / 4, 9 / 10, 1 / 4]
    let f : Fin 3 → Fin 3 := id
    (∀ b, load s f b ≤ 1) ∧
    (∀ b b' : Fin 3, (b : ℕ) + 1 = b' → 1 < load s f b + load s f b') ∧
    ¬ ((3 : ℚ) < 2 * ∑ i, s i) := by
  refine ⟨fun b ↦ ?_, fun b b' h ↦ ?_, ?_⟩
  · fin_cases b <;> simp <;> norm_num
  · fin_cases b <;> fin_cases b' <;> simp at h ⊢ <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num

end Checks
