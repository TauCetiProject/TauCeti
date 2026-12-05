/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Int.Sum

/-!
# Sums of finite sets of natural numbers

A finite set `s` of natural numbers has sum at least `0 + 1 + ⋯ + (#s - 1)`, the sum of the
initial segment `range #s` of the same size, and the inequality is strict as soon as `s`
contains an element at least `#s`, that is, unless `s` is that initial segment. Equivalently,
`n` distinct natural numbers sum to at least `n (n - 1) / 2`, with equality only for
`0, 1, …, n - 1`. This is the natural-number form of Mathlib's `Finset.sum_range_le_sum`,
which bounds sums of finite sets of integers bounded below.

## Main results

* `Finset.sum_range_card_le_sum`: `∑ i ∈ range #s, i ≤ ∑ i ∈ s, i`.
* `Finset.sum_range_card_lt_sum`: the inequality is strict when some `a ∈ s` has `#s ≤ a`.
* `Fintype.sum_range_card_le_sum_of_injective`,
  `Fintype.sum_range_card_lt_sum_of_injective`: the same bounds for the values of an injective
  function `e : ι → ℕ` on a finite type, compared with `∑ i ∈ range (card ι), i`.
-/

public section

namespace Finset

/-- A finite set of natural numbers has sum at least that of the initial segment `range #s` of the
same size: `0 + 1 + ⋯ + (#s - 1) ≤ ∑ i ∈ s, i`. -/
theorem sum_range_card_le_sum (s : Finset ℕ) : ∑ i ∈ range #s, i ≤ ∑ i ∈ s, i := by
  have h := sum_range_le_sum (s := s.map Nat.castEmbedding) (c := 0) (by simp)
  simp only [card_map, zero_add, sum_map, Nat.castEmbedding_apply] at h
  rw [← Nat.cast_sum, ← Nat.cast_sum] at h
  exact_mod_cast h

/-- A finite set of natural numbers containing an element `a ≥ #s` has sum strictly larger than
that of the initial segment `range #s` of the same size. -/
theorem sum_range_card_lt_sum {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) (hle : #s ≤ a) :
    ∑ i ∈ range #s, i < ∑ i ∈ s, i := by
  have herase := sum_range_card_le_sum (s.erase a)
  obtain ⟨m, hm⟩ : ∃ m, #s = m + 1 := ⟨#s - 1, by have := card_pos.2 ⟨a, ha⟩; omega⟩
  rw [card_erase_of_mem ha, hm, Nat.add_sub_cancel] at herase
  rw [← add_sum_erase s _ ha, hm, sum_range_succ]
  omega

end Finset

namespace Fintype

open Finset

variable {ι : Type*} [Fintype ι] {e : ι → ℕ}

/-- The values of an injective function `e : ι → ℕ` on a finite type have sum at least
`0 + 1 + ⋯ + (card ι - 1)`. -/
theorem sum_range_card_le_sum_of_injective (he : Function.Injective e) :
    ∑ i ∈ range (card ι), i ≤ ∑ i, e i := by
  simpa using sum_range_card_le_sum (univ.map ⟨e, he⟩)

/-- The values of an injective function `e : ι → ℕ` on a finite type, one of which is at least
`card ι`, have sum strictly larger than `0 + 1 + ⋯ + (card ι - 1)`. -/
theorem sum_range_card_lt_sum_of_injective (he : Function.Injective e) {i : ι}
    (hi : card ι ≤ e i) : ∑ i ∈ range (card ι), i < ∑ i, e i := by
  simpa using sum_range_card_lt_sum (s := univ.map ⟨e, he⟩) (mem_map_of_mem _ (mem_univ i))
    (by simpa using hi)

end Fintype
