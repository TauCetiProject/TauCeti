/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Rotate
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Raney's cycle lemma

If a list `a₀, …, a_{m-1}` of integers has sum `1`, exactly one of its `m` cyclic shifts
`l.rotate j`, `j < m`, has all its nonempty prefix sums positive (Raney; Graham–Knuth–Patashnik,
§7.5). The entries are arbitrary integers; for entries at most `1` and any positive sum `k` the
count is `k`, which is the cycle lemma of Dvoretzky and Motzkin,
`TauCeti.card_filter_forall_pos_rotate_eq` (applied to the negated steps of the reversed list).

The proof follows Graham–Knuth–Patashnik. Extend the prefix sums `S` periodically, so that
`S (n + m) = S n + 1`, and let `R t = min {S (t + i) | i < m}` be the minimum over a window of
one period. Then `R t = min (S t) (R (t + 1))`, the shift by `j` is good exactly when
`R j < R (j + 1)`, and the increments `R (j + 1) - R j` over one period are nonnegative and add
up to `R m - R 0 = 1`, so exactly one of them is positive.

## Main results

* `List.card_filter_sum_take_rotate_pos`: Raney's cycle lemma.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley,
  1994, §7.5, p. 360, with the proof on p. 361.

Adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), file
`COMB/LagrangeInversion/CycleLemma.lean` (`card_filter_partialSumsPos_rotate_eq_one` and the
window-minimum lemmas before it).
-/

public section

open Finset

section Periodic

/-- The minimum of `S` over the window `t, t + 1, …, t + m - 1`. -/
private noncomputable def windowMin (S : ℕ → ℤ) {m : ℕ} (hm : 0 < m) (t : ℕ) : ℤ :=
  ((range m).image fun i ↦ S (t + i)).min' ((nonempty_range_iff.mpr hm.ne').image _)

variable {S : ℕ → ℤ} {m : ℕ} (hm : 0 < m)

/-- The window minimum is at most every value in the window. -/
private theorem windowMin_le (t : ℕ) {i : ℕ} (hi : i < m) : windowMin S hm t ≤ S (t + i) :=
  min'_le _ _ (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)

/-- The window minimum is attained in the window. -/
private theorem exists_windowMin_eq (t : ℕ) : ∃ i < m, windowMin S hm t = S (t + i) := by
  obtain ⟨i, hi, h⟩ := mem_image.mp (min'_mem ((range m).image fun i ↦ S (t + i))
    ((nonempty_range_iff.mpr hm.ne').image _))
  exact ⟨i, mem_range.mp hi, h.symm⟩

/-- The values of `S` after `j` within one period all exceed `S j` exactly when `S j` is below
the window minimum starting at `j + 1`. -/
private theorem forall_lt_iff_lt_windowMin (j : ℕ) :
    (∀ i < m, S j < S (j + i + 1)) ↔ S j < windowMin S hm (j + 1) := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := exists_windowMin_eq hm (j + 1)
    rw [he, add_right_comm]
    exact h i hi
  · intro h i hi
    have := windowMin_le (S := S) hm (j + 1) hi
    rw [add_right_comm] at this
    exact h.trans_le this

variable (hS : ∀ n, S (n + m) = S n + 1)
include hm hS

/-- If `S (n + m) = S n + 1`, the window minimum satisfies `R t = min (S t) (R (t + 1))`. -/
private theorem windowMin_eq_min (t : ℕ) :
    windowMin S hm t = min (S t) (windowMin S hm (t + 1)) := by
  have h0 : windowMin S hm t ≤ S t := by simpa using windowMin_le hm t hm
  refine le_antisymm (le_min h0 ?_) ?_
  · obtain ⟨i, hi, h⟩ := exists_windowMin_eq hm (t + 1)
    rw [h]
    rcases Nat.lt_or_ge (i + 1) m with h' | h'
    · simpa [add_assoc, add_comm 1 i] using windowMin_le hm t h'
    · obtain rfl : i + 1 = m := by omega
      rw [add_assoc, add_comm 1 i, hS]
      linarith
  · obtain ⟨i, hi, h⟩ := exists_windowMin_eq hm t
    rw [h]
    rcases i with _ | i
    · exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      simpa [add_assoc, add_comm 1 i] using windowMin_le hm (t + 1) (i := i) (by omega)

/-- If `S (n + m) = S n + 1`, the window minimum also increases by `1` over a period. -/
private theorem windowMin_add_period (t : ℕ) : windowMin S hm (t + m) = windowMin S hm t + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi, h⟩ := exists_windowMin_eq hm t
    rw [h, ← hS, add_right_comm]
    exact windowMin_le (S := S) hm (t + m) hi
  · obtain ⟨i, hi, h⟩ := exists_windowMin_eq hm (t + m)
    rw [h, add_right_comm, hS]
    linarith [windowMin_le (S := S) hm t hi]

/-- **The cycle lemma for a sequence that increases by `1` over each period.** If
`S (n + m) = S n + 1` with `m ≥ 1`, exactly one `j < m` has `S j < S (j + i + 1)` for all
`i < m`. -/
private theorem card_filter_forall_lt_eq_one :
    ((range m).filter fun j ↦ ∀ i < m, S j < S (j + i + 1)).card = 1 := by
  -- The increments `R (j + 1) - R j` are nonnegative, positive exactly at the good `j`, and
  -- add up to `1`.
  have hd : ∑ j ∈ range m, (windowMin S hm (j + 1) - windowMin S hm j) = 1 := by
    have h := windowMin_add_period hm hS 0
    rw [zero_add] at h
    rw [sum_range_sub (windowMin S hm), h, add_sub_cancel_left]
  have hinc (j : ℕ) : windowMin S hm (j + 1) - windowMin S hm j =
      if S j < windowMin S hm (j + 1) then windowMin S hm (j + 1) - S j else 0 := by
    rw [windowMin_eq_min hm hS j]
    split_ifs with h
    · rw [min_eq_left h.le]
    · rw [min_eq_right (not_lt.mp h), sub_self]
  simp_rw [hinc] at hd
  have hle : (((range m).filter fun j ↦ ∀ i < m, S j < S (j + i + 1)).card : ℤ) ≤ 1 := by
    rw [← hd, card_filter, Nat.cast_sum]
    refine sum_le_sum fun j _ ↦ ?_
    split_ifs with h1 h2 h2
    · simp only [Nat.cast_one]
      linarith [(forall_lt_iff_lt_windowMin hm j).mp h1]
    · exact absurd ((forall_lt_iff_lt_windowMin hm j).mp h1) h2
    · exact absurd ((forall_lt_iff_lt_windowMin hm j).mpr h2) h1
    · simp
  have hpos : ((range m).filter fun j ↦ ∀ i < m, S j < S (j + i + 1)) ≠ ∅ := by
    rw [Ne, filter_eq_empty_iff]
    intro h
    -- With no good `j` every increment vanishes, so the increments would add up to `0`.
    rw [sum_eq_zero fun j hj ↦ by
      simp [(not_congr (forall_lt_iff_lt_windowMin hm j)).mp (h hj)]] at hd
    simp at hd
  have := card_pos.2 (ne_empty_iff_nonempty.1 hpos)
  omega

end Periodic

namespace List

/-- The partial sums of the periodic extension of a list: the sum of the first `n` terms of
`l ++ l ++ l ++ ⋯`. -/
private def cyclicPartialSum (l : List ℤ) (n : ℕ) : ℤ :=
  ∑ t ∈ Finset.range n, l.getD (t % l.length) 0

/-- The prefix sums of a cyclic shift of `l` are differences of cyclic partial sums of `l`. -/
private theorem sum_take_rotate_eq_sub (l : List ℤ) (j : ℕ) {i : ℕ} (hi : i ≤ l.length) :
    ((l.rotate j).take i).sum = cyclicPartialSum l (j + i) - cyclicPartialSum l j := by
  rw [cyclicPartialSum, cyclicPartialSum, Finset.sum_range_add, add_sub_cancel_left]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.sum_take_succ _ _ (by simpa using hi), ih (by omega), Finset.sum_range_succ]
    simp [List.getElem_rotate, Nat.add_comm, Nat.mod_lt _ (show 0 < l.length by omega)]

/-- Over one period the cyclic partial sum is the sum of `l`. -/
private theorem cyclicPartialSum_length (l : List ℤ) : cyclicPartialSum l l.length = l.sum := by
  simpa [cyclicPartialSum] using (sum_take_rotate_eq_sub l 0 le_rfl).symm

/-- The cyclic partial sums increase by the sum of `l` over each period. -/
private theorem cyclicPartialSum_add_length (l : List ℤ) (n : ℕ) :
    cyclicPartialSum l (n + l.length) = cyclicPartialSum l n + l.sum := by
  rw [← cyclicPartialSum_length]
  unfold cyclicPartialSum
  rw [add_comm n, Finset.sum_range_add, add_comm]
  simp [Nat.add_mod_left]

open Classical in
/-- **Raney's cycle lemma** (Graham–Knuth–Patashnik, §7.5, p. 360). If a list of integers has
sum `1`, exactly one index `j < l.length` makes every nonempty prefix of `l.rotate j` have
positive sum. -/
theorem card_filter_sum_take_rotate_pos {l : List ℤ} (hl : l.sum = 1) :
    ((Finset.range l.length).filter fun j ↦
        ∀ i ∈ Finset.Icc 1 l.length, 0 < ((l.rotate j).take i).sum).card = 1 := by
  have hm : 0 < l.length := List.length_pos_iff.mpr (by rintro rfl; simp at hl)
  have hS (n : ℕ) : cyclicPartialSum l (n + l.length) = cyclicPartialSum l n + 1 := by
    rw [cyclicPartialSum_add_length, hl]
  convert card_filter_forall_lt_eq_one hm hS using 2
  ext j
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have := h (i + 1) (Finset.mem_Icc.2 ⟨by omega, hi⟩)
    rwa [sum_take_rotate_eq_sub l j (i := i + 1) hi, sub_pos, ← add_assoc] at this
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    rw [sum_take_rotate_eq_sub l j hi2, sub_pos]
    simpa [show j + (i - 1) + 1 = j + i by omega] using h (i - 1) (by omega)

end List
