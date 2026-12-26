/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Finset.Powerset
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Subsets without consecutive elements on a line and on a circle

A set of `m` points in a row has `(m + 1 - k).choose k` subsets of size `k` that contain no two
neighbouring points. When the points are arranged in a circle, so that the last point is also a
neighbour of the first, the number `K(m, k)` of such subsets satisfies
`(m - k) * K(m, k) = m * (m - k).choose k`.

For `n ≥ 2` and `m = 2 * n`, the counts `K(m, k)` are the rook numbers of the ménage board, which
consists of the cells `(i, i)` and `(i, i + 1)` with `i` modulo `n`: its `2 * n` cells can be listed
around a circle so that two of them share a row or a column exactly when they are neighbours. The
counts therefore enter Touchard's formula for the ménage problem.

The points on a line are the elements of an interval of `ℕ`, and those on a circle are the elements
of `Fin m`, each followed by its image under `finRotate m`. On the circle with one point, that
point is its own neighbour, so `K(1, 1) = 0`.

## Main definitions

* `TauCeti.circularNonconsecutive m k`: the `k`-subsets of `m` points on a circle with no two
  consecutive points.

## Main results

* `Nat.card_filter_powersetCard_Ico_add_one_notMem`: the count on a line, for the points of any
  interval of natural numbers; `Nat.card_filter_powersetCard_range_add_one_notMem` is the case of
  `{0, …, m - 1}`.
* `TauCeti.card_circularNonconsecutive`: the count on a circle as a sum of two binomial
  coefficients.
* `TauCeti.sub_mul_card_circularNonconsecutive`: the count on a circle as the product formula above,
  for all `m` and `k`; `TauCeti.card_circularNonconsecutive_eq_div` is its form as a quotient.
* `TauCeti.circularNonconsecutive_eq_empty_iff`: at most half of the points on a circle can be
  chosen without choosing two consecutive ones.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.3, Lemma 2.3.4 and its proofs, and Exercise 1.34 (with `j = 2`) for the count on a
  line.
* C. Defant, AxiomProver, *EnumerativeCombinatorics*,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0,
  `EnumerativeCombinatorics/InclusionExclusion/Menage.lean`. The two counts follow
  `card_linearNonconsecutiveNat` and `card_circularNonconsecutive` there, which split according to
  whether the last point is chosen; the definition `circularNonconsecutive` is in
  `EnumerativeCombinatorics/Definitions.lean`.
-/

public section

open Finset

/-- For `S ⊆ {a, …, n - 1}`, the set `insert n S` has no two consecutive elements exactly when `S`
has none and `S ⊆ {a, …, n - 2}`. -/
private theorem Nat.filter_powersetCard_Ico_insert (a n k : ℕ) :
    {S ∈ (Ico a n).powersetCard k | ∀ i ∈ insert n S, i + 1 ∉ insert n S} =
      {S ∈ (Ico a (n - 1)).powersetCard k | ∀ i ∈ S, i + 1 ∉ S} := by
  ext S
  simp only [mem_filter, mem_powersetCard, subset_iff, mem_Ico, mem_insert]
  grind

/-- **Subsets of a line without consecutive elements.** The interval `{a, …, b - 1}` of natural
numbers, with `b - a` elements, has `(b - a + 1 - k).choose k` subsets of size `k` that contain no
two consecutive numbers. -/
theorem Nat.card_filter_powersetCard_Ico_add_one_notMem (a b k : ℕ) :
    #{S ∈ (Ico a b).powersetCard k | ∀ i ∈ S, i + 1 ∉ S} = (b - a + 1 - k).choose k := by
  induction b using Nat.strong_induction_on generalizing k with
  | _ b ih =>
  obtain _ | k := k
  · simp [filter_singleton]
  obtain hab | hab := le_or_gt b a
  · simp [Ico_eq_empty_of_le hab, Nat.sub_eq_zero_of_le hab]
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  rw [Nat.Ico_succ_right_eq_insert_Ico (by omega),
    card_filter_powersetCard_succ_insert right_notMem_Ico, ih n (by omega)]
  obtain rfl | han := (Nat.le_of_lt_succ hab).eq_or_lt
  · obtain _ | k := k <;> simp [filter_singleton]
  rw [filter_powersetCard_Ico_insert, ih (n - 1) (by omega)]
  obtain ⟨d, rfl⟩ : ∃ d, n = a + (d + 1) := ⟨n - a - 1, by omega⟩
  rw [show a + (d + 1) - a + 1 - (k + 1) = d + 1 - k by omega,
    show a + (d + 1) - 1 - a + 1 - k = d + 1 - k by omega,
    show a + (d + 1) + 1 - a + 1 - (k + 1) = d + 2 - k by omega]
  obtain hk | hk := le_or_gt k (d + 1)
  · rw [show d + 2 - k = d + 1 - k + 1 by omega, Nat.choose_succ_succ', add_comm]
  · simp [Nat.sub_eq_zero_of_le hk, Nat.sub_eq_zero_of_le hk.le,
      Nat.choose_eq_zero_of_lt (Nat.zero_lt_of_lt hk)]

/-- The set `{0, …, m - 1}` has `(m + 1 - k).choose k` subsets of size `k` that contain no two
consecutive numbers. -/
theorem Nat.card_filter_powersetCard_range_add_one_notMem (m k : ℕ) :
    #{S ∈ (range m).powersetCard k | ∀ i ∈ S, i + 1 ∉ S} = (m + 1 - k).choose k := by
  simpa using Nat.card_filter_powersetCard_Ico_add_one_notMem 0 m k

namespace TauCeti

variable {m k : ℕ}

/-- The `k`-subsets of `m` points on a circle with no two consecutive points: those disjoint from
their image under `finRotate m`. -/
def circularNonconsecutive (m k : ℕ) : Finset (Finset (Fin m)) :=
  {T ∈ (univ : Finset (Fin m)).powersetCard k | Disjoint T (T.map (finRotate m).toEmbedding)}

theorem circularNonconsecutive_def (m k : ℕ) :
    circularNonconsecutive m k = {T ∈ (univ : Finset (Fin m)).powersetCard k |
      Disjoint T (T.map (finRotate m).toEmbedding)} := (rfl)

/-- A set of points on a circle belongs to `circularNonconsecutive m k` exactly when it has `k`
elements and contains the successor of none of them. -/
@[simp]
theorem mem_circularNonconsecutive {T : Finset (Fin m)} :
    T ∈ circularNonconsecutive m k ↔ #T = k ∧ ∀ i ∈ T, finRotate m i ∉ T := by
  simp only [circularNonconsecutive_def, mem_filter, mem_powersetCard_univ, disjoint_right,
    forall_mem_map, Equiv.coe_toEmbedding]

@[simp]
theorem circularNonconsecutive_zero (m : ℕ) : circularNonconsecutive m 0 = {∅} := by
  ext T
  simp +contextual

/-- Points on a circle, read on the line `{0, …, m}`: the condition for the circle is the one for
the line together with not choosing both ends. -/
private theorem card_circularNonconsecutive_succ (m k : ℕ) :
    #(circularNonconsecutive (m + 1) k) =
      #{S ∈ (range (m + 1)).powersetCard k | (∀ i ∈ S, i + 1 ∉ S) ∧ ¬(m ∈ S ∧ 0 ∈ S)} := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, filter_map, card_map]
  congr 1
  ext T
  have key : (∀ i ∈ T, finRotate (m + 1) i ∉ T) ↔ ∀ x ∈ T.map Fin.valEmbedding,
      (if x + 1 = m + 1 then 0 else x + 1) ∉ T.map Fin.valEmbedding := by
    rw [forall_mem_map]
    refine forall₂_congr fun i _ ↦ ?_
    rw [Fin.valEmbedding_apply, ← Fin.coe_finRotate_eq_ite, ← Fin.valEmbedding_apply, mem_map']
  have lt : ∀ x ∈ T.map Fin.valEmbedding, x < m + 1 := by simp
  simp only [mem_circularNonconsecutive, key, mem_filter, mem_powersetCard_univ,
    Function.comp_apply, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  generalize T.map Fin.valEmbedding = U at lt
  grind

/-- **Subsets of a circle without consecutive elements**, as a sum of two binomial coefficients:
the first counts the subsets avoiding a given point, the second those containing it. -/
theorem card_circularNonconsecutive (hm : 2 ≤ m) (hk : 1 ≤ k) :
    #(circularNonconsecutive m k) = (m - k).choose k + (m - k - 1).choose (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have avoid : #{S ∈ (range n).powersetCard (k + 1) |
      (∀ i ∈ S, i + 1 ∉ S) ∧ ¬(n ∈ S ∧ 0 ∈ S)} = (n + 1 - (k + 1)).choose (k + 1) := by
    rw [← Nat.card_filter_powersetCard_range_add_one_notMem]
    congr 1
    ext S
    simp only [mem_filter, mem_powersetCard, subset_iff, mem_range]
    grind
  have contain : #{S ∈ (range n).powersetCard k | (∀ i ∈ insert n S, i + 1 ∉ insert n S) ∧
      ¬(n ∈ insert n S ∧ 0 ∈ insert n S)} = (n - 1 - 1 + 1 - k).choose k := by
    rw [← Nat.card_filter_powersetCard_Ico_add_one_notMem]
    congr 1
    ext S
    simp only [mem_filter, mem_powersetCard, subset_iff, mem_range, mem_Ico, mem_insert]
    grind
  rw [card_circularNonconsecutive_succ, range_add_one,
    card_filter_powersetCard_succ_insert notMem_range_self, avoid, contain]
  obtain rfl | hn := (Nat.le_of_succ_le_succ hm).eq_or_lt
  · cases k <;> simp
  · rw [show n - 1 - 1 + 1 - k = n + 1 - (k + 1) - 1 by omega, Nat.add_sub_cancel]

/-- **Subsets of a circle without consecutive elements.** The number `K(m, k)` of `k`-subsets of
`m` points on a circle with no two consecutive points satisfies
`(m - k) * K(m, k) = m * (m - k).choose k`, with natural-number subtraction. -/
theorem sub_mul_card_circularNonconsecutive (m k : ℕ) :
    (m - k) * #(circularNonconsecutive m k) = m * (m - k).choose k := by
  obtain _ | k := k
  · simp
  obtain hm | hm := le_or_gt m (k + 1)
  · simp [Nat.sub_eq_zero_of_le hm]
  rw [card_circularNonconsecutive (by omega) (by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 + (k + 1) := ⟨m - (k + 2), by omega⟩
  simp only [Nat.add_sub_cancel]
  linear_combination Nat.add_one_mul_choose_eq n k

/-- There is no `k`-subset of `m` points on a circle without two consecutive points exactly when
`k` is more than half of `m`. -/
@[simp]
theorem circularNonconsecutive_eq_empty_iff : circularNonconsecutive m k = ∅ ↔ m < 2 * k := by
  refine ⟨fun h ↦ ?_, fun h ↦ eq_empty_of_forall_notMem fun T hT ↦ ?_⟩
  · have hmul := sub_mul_card_circularNonconsecutive m k
    rw [h, card_empty, mul_zero, zero_eq_mul, Nat.choose_eq_zero_iff] at hmul
    by_contra! hkm
    obtain rfl | hm := hmul
    · obtain rfl : k = 0 := by omega
      simp at h
    · omega
  · rw [circularNonconsecutive_def, mem_filter, mem_powersetCard_univ] at hT
    have := card_le_univ (T.disjUnion _ hT.2)
    rw [card_disjUnion, card_map, Fintype.card_fin] at this
    omega

/-- For `m ≠ 0`, the number of `k`-subsets of `m` points on a circle with no two consecutive points
is `m * (m - k).choose k / (m - k)`. For `k < m` the division is exact, by
`sub_mul_card_circularNonconsecutive`; for `m ≤ k` both sides are `0`. -/
theorem card_circularNonconsecutive_eq_div (hm : m ≠ 0) (k : ℕ) :
    #(circularNonconsecutive m k) = m * (m - k).choose k / (m - k) := by
  obtain h | h := lt_or_ge k m
  · rw [← sub_mul_card_circularNonconsecutive, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt h)]
  · rw [Nat.sub_eq_zero_of_le h, Nat.div_zero, card_eq_zero, circularNonconsecutive_eq_empty_iff]
    omega

end TauCeti
