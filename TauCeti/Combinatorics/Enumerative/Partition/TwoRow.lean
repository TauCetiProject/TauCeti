/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Partitions with at most two parts

The partitions with at most two parts are the `(m + k, k)`, where `k` is the smaller part, possibly
zero, and `m` is the difference of the two. They are the shapes in the product of two complete
homogeneous symmetric functions. Recording the difference and the smaller part, and not the two
parts, makes `(m + k, k)` a partition of `m + 2 k` for all `m` and `k`, with no inequality to carry.

The extreme cases are the one-row shape `(m)`, for `k = 0`, and the rectangle `(k, k)`, for `m = 0`.
The conjugate of `(m + k, k)` is `(2ᵏ, 1ᵐ)`.

## Main definitions

* `TauCeti.Nat.Partition.twoRow m k`: the partition `(m + k, k)` of `m + 2 * k`.

## Main results

* `TauCeti.Nat.Partition.sort_parts_twoRow`: the decreasingly sorted parts, for `k ≠ 0`.
* `TauCeti.Nat.Partition.twoRow_zero`, `TauCeti.Nat.Partition.twoRow_one`: the shapes `(m)` and
  `(m + 1, 1)`.
* `Nat.Partition.card_parts_le_two_iff`: the partitions with at most two parts are the
  `(m + k, k)`.
* `TauCeti.Nat.Partition.twoRow_parts_inj`: the parts of `(m + k, k)` determine `m` and `k`.
* `TauCeti.Nat.Partition.conjugate_parts_twoRow`: the conjugate is `(2ᵏ, 1ᵐ)`.
* `TauCeti.Nat.Partition.conjugate_parts_singletonSecondRow`,
  `Nat.Partition.conjugate_parts_eq_cons_two_replicate_one_iff`: the case `k = 1`, that the
  conjugate of `(n + 1, 1)` is `(2, 1ⁿ)`, and that no other partition has this conjugate.
* `YoungDiagram.rowLen_ofPartition_twoRow_zero`, `YoungDiagram.rowLen_ofPartition_twoRow_one`: the
  row lengths of the Young diagram.
-/

public section

namespace TauCeti

namespace Nat.Partition

/-- The partition `(m + k, k)` of `m + 2 * k`, with at most two parts: `k` is the smaller part and
`m` the difference of the two. A part equal to zero is dropped, so this is `(m)` for `k = 0`, and
empty for `m = k = 0`. -/
def twoRow (m k : ℕ) : (m + 2 * k).Partition :=
  _root_.Nat.Partition.ofSums (m + 2 * k) {m + k, k} (by
    rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega)

/-- The parts of `(m + k, k)`, for all `m` and `k`: the nonzero ones among `m + k` and `k`. -/
theorem twoRow_parts (m k : ℕ) :
    (twoRow m k).parts = ({m + k, k} : Multiset ℕ).filter (· ≠ 0) := by
  simp [twoRow]

/-- The parts of `(m + k, k)` for `k ≠ 0`. -/
@[simp]
theorem twoRow_parts_of_ne_zero (m : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (twoRow m k).parts = {m + k, k} := by
  simp [twoRow_parts, Multiset.filter_eq_self, hk]

/-- The partition `(m + k, k)` has at most two parts. -/
theorem card_parts_twoRow_le (m k : ℕ) : (twoRow m k).parts.card ≤ 2 := by
  rw [twoRow_parts]
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (Multiset.card_pair _ _)

/-- The decreasingly sorted parts of `(m + k, k)` for `k ≠ 0`. -/
theorem sort_parts_twoRow (m : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (twoRow m k).parts.sort (· ≥ ·) = [m + k, k] := by
  rw [twoRow_parts_of_ne_zero m hk, Multiset.insert_eq_cons,
    Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

/-- With smaller part zero, `(m + k, k)` is the one-row partition `(m)`. -/
@[simp]
theorem twoRow_zero (m : ℕ) : twoRow m 0 = _root_.Nat.Partition.indiscrete m := by
  ext1
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [twoRow_parts, hm, Multiset.filter_singleton]

/-- With smaller part one, `(m + k, k)` is `(m + 1, 1)`. -/
@[simp]
theorem twoRow_one (m : ℕ) : twoRow m 1 = singletonSecondRow m := by
  ext1
  rw [twoRow_parts_of_ne_zero m one_ne_zero, singletonSecondRow_parts]

/-- **The partitions with at most two parts are the `(m + k, k)`**. The equality is one of parts,
because `m + 2 * k` is only propositionally equal to `n`. -/
theorem _root_.Nat.Partition.card_parts_le_two_iff {n : ℕ} (μ : n.Partition) :
    μ.parts.card ≤ 2 ↔ ∃ m k, m + 2 * k = n ∧ μ.parts = (twoRow m k).parts := by
  refine ⟨fun h => ?_, fun ⟨m, k, _, h⟩ => h ▸ card_parts_twoRow_le m k⟩
  have hsum := μ.parts_sum
  have hpos : ∀ i ∈ μ.parts, i ≠ 0 := fun i hi => (μ.parts_pos hi).ne'
  obtain hc | hc | hc : μ.parts.card = 0 ∨ μ.parts.card = 1 ∨ μ.parts.card = 2 := by omega
  · rw [Multiset.card_eq_zero] at hc
    exact ⟨0, 0, by simpa [hc] using hsum, by simp [hc]⟩
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
    have ha0 : a ≠ 0 := hpos a (by simp [ha])
    exact ⟨a, 0, by simpa [ha] using hsum, by simp [ha, ha0]⟩
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
    wlog hle : b ≤ a generalizing a b
    · exact this b a (hab.trans (Multiset.pair_comm a b)) (Nat.le_of_not_le hle)
    have hb0 : b ≠ 0 := hpos b (by simp [hab])
    refine ⟨a - b, b, ?_, by rw [twoRow_parts_of_ne_zero _ hb0, Nat.sub_add_cancel hle, hab]⟩
    simp only [hab, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    omega

/-- The parts of `(m + k, k)` determine `m` and `k`. -/
@[simp]
theorem twoRow_parts_inj {m k m' k' : ℕ} :
    (twoRow m k).parts = (twoRow m' k').parts ↔ m = m' ∧ k = k' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hsum := congrArg Multiset.sum h
  have hsup := congrArg Multiset.sup h
  have hs (m k : ℕ) : (twoRow m k).parts.sup = m + k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rcases eq_or_ne m 0 with rfl | hm <;> simp [*]
    · simp [hk]
  rw [(twoRow m k).parts_sum, (twoRow m' k').parts_sum] at hsum
  rw [hs, hs] at hsup
  omega

/-- **The conjugate of `(m + k, k)` is `(2ᵏ, 1ᵐ)`**: each of the first `k` columns of the diagram
has two cells and each of the next `m` columns has one. -/
theorem conjugate_parts_twoRow (m k : ℕ) :
    (twoRow m k).conjugate.parts = Multiset.replicate k 2 + Multiset.replicate m 1 := by
  ext j
  rcases eq_or_ne j 0 with rfl | hj
  · rw [(twoRow m k).conjugate.count_parts_zero]
    simp [Multiset.count_replicate]
  have hleft : ∀ i ∈ Finset.range k, ((twoRow m k).parts.filter (i < ·)).card = 2 := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    simp [twoRow_parts_of_ne_zero m (Nat.ne_zero_of_lt hi), hi, Nat.lt_add_left m hi,
      Multiset.filter_singleton]
  have hright : ∀ i ∈ Finset.range m, ((twoRow m k).parts.filter (k + i < ·)).card = 1 := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    rcases eq_or_ne k 0 with rfl | hk
    · simp [Nat.ne_zero_of_lt hi, hi, Multiset.filter_singleton]
    · have h : k + i < m + k := by omega
      simp [twoRow_parts_of_ne_zero m hk, h, Multiset.filter_singleton]
  rw [(twoRow m k).count_conjugate_parts_eq_card_filter hj (m := k + m)
    (by simp [twoRow_parts]; omega), Finset.card_filter, Finset.sum_range_add,
    Finset.sum_congr rfl fun i hi ↦ congrArg (if · = j then 1 else 0) (hleft i hi),
    Finset.sum_congr rfl fun i hi ↦ congrArg (if · = j then 1 else 0) (hright i hi)]
  simp [Multiset.count_replicate]

/-- The square `(2, 2)` is its own conjugate. -/
@[simp]
theorem conjugate_twoRow_zero_two : (twoRow 0 2).conjugate = twoRow 0 2 := by
  ext1
  simp [conjugate_parts_twoRow, Multiset.replicate_succ, Multiset.insert_eq_cons,
    -_root_.Nat.Partition.conjugate_parts]

/-- **The conjugate of the shape `(n + 1, 1)` is `(2, 1ⁿ)`**: the first column of `(n + 1, 1)` has
two cells and each of the next `n` columns has one. -/
theorem conjugate_parts_singletonSecondRow (n : ℕ) :
    (singletonSecondRow n).conjugate.parts = 2 ::ₘ Multiset.replicate n 1 := by
  rw [← twoRow_one, conjugate_parts_twoRow, Multiset.replicate_one, Multiset.singleton_add]

/-- The shape `(2, 1)` of `3` is its own conjugate. -/
@[simp]
theorem conjugate_singletonSecondRow_one :
    (singletonSecondRow 1).conjugate = singletonSecondRow 1 := by
  ext1
  rw [conjugate_parts_singletonSecondRow, singletonSecondRow_parts, Multiset.replicate_one,
    Multiset.insert_eq_cons]

/-- A partition of `n` has conjugate `(2, 1ⁿ⁻²)` if and only if its parts are `{n - 1, 1}`. Both
sides are false for `n < 2`. -/
theorem _root_.Nat.Partition.conjugate_parts_eq_cons_two_replicate_one_iff {n : ℕ}
    (μ : n.Partition) :
    μ.conjugate.parts = 2 ::ₘ Multiset.replicate (n - 2) 1 ↔ μ.parts = {n - 1, 1} := by
  match n with
  | 0 => simp [_root_.Nat.Partition.partition_zero_parts]
  | 1 => simp [_root_.Nat.Partition.partition_one_parts]
  | m + 2 =>
    have h : μ.conjugate = (singletonSecondRow m).conjugate ↔ μ = singletonSecondRow m :=
      (Function.Involutive.injective _root_.Nat.Partition.conjugate_conjugate).eq_iff
    simpa only [Nat.add_sub_cancel, Nat.succ_sub_one, _root_.Nat.Partition.ext_iff,
      conjugate_parts_singletonSecondRow, singletonSecondRow_parts] using h

end Nat.Partition

end TauCeti

namespace YoungDiagram

/-- The first row of the Young diagram of `(m + k, k)` has `m + k` cells. -/
theorem rowLen_ofPartition_twoRow_zero (m k : ℕ) :
    (ofPartition (TauCeti.Nat.Partition.twoRow m k)).rowLen 0 = m + k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [rowLen_zero_ofPartition, TauCeti.Nat.Partition.twoRow_parts, add_zero]
    rcases eq_or_ne m 0 with rfl | hm <;> simp [*, Multiset.filter_singleton]
  · rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_twoRow m hk, List.getD_cons_zero]

/-- The second row of the Young diagram of `(m + k, k)` has `k` cells. -/
theorem rowLen_ofPartition_twoRow_one (m k : ℕ) :
    (ofPartition (TauCeti.Nat.Partition.twoRow m k)).rowLen 1 = k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [TauCeti.Nat.Partition.twoRow_zero]
    simp
  · rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_twoRow m hk, List.getD_cons_succ,
      List.getD_cons_zero]

end YoungDiagram
