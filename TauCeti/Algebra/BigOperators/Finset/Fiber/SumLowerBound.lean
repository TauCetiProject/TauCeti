/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# The smallest sum of a natural-valued map with small fibres

Let `κ : ι → ℕ` take each value at most `h` times on a finite set `s`. Its sum over `s` is then at
least the sum obtained by filling the values `0, 1, 2, …` with `h` elements each, which is
`∑ i ∈ range #s, i / h` (`Finset.sum_range_div_le_sum_of_card_filter_le`); and this sum is at
least `#s (#s - h) / (2 h)` (`Finset.mul_sub_le_two_mul_mul_sum_range_div`). For `h = 1`, so for
an injective map, the bound is `0 + 1 + ⋯ + (#s - 1) = #s (#s - 1) / 2`.

This is the combinatorial step of Laurent's interpolation determinants. Expanding a determinant
of power series by multilinearity in its columns gives a sum over the ways of choosing one
coefficient order `κ j` in each column `j`, and such a term vanishes as soon as more than `h`
columns pick the same order `k` while the coefficient matrix of order `k` has rank at most `h`.
The surviving terms have total order at least `∑ i ∈ range #s, i / h`.

## Main results

* `Finset.sum_range_div_le_sum_of_card_filter_le`: if every fibre of `κ` on `s` has at most `h`
  elements, then `∑ i ∈ range #s, i / h ≤ ∑ i ∈ s, κ i`.
* `Finset.mul_sub_le_two_mul_mul_sum_range_div`: `L (L - h) ≤ 2 h ∑ i ∈ range L, i / h` for
  `0 < h`.
-/

public section

namespace Finset

/-- **The smallest sum of a map with fibres of size at most `h`.** If `κ` takes each value at
most `h` times on `s`, then its sum over `s` is at least `∑ i ∈ range #s, i / h`: the sum of the
map that takes the values `0, 1, 2, …` in turn, `h` times each. -/
theorem sum_range_div_le_sum_of_card_filter_le {ι : Type*} (s : Finset ι)
    (κ : ι → ℕ) {h : ℕ} (hκ : ∀ k, #{i ∈ s | κ i = k} ≤ h) :
    ∑ i ∈ range #s, i / h ≤ ∑ i ∈ s, κ i := by
  classical
  induction s using Finset.induction_on_max_value κ with
  | empty => simp
  | insert a s ha hmax ih =>
    have hfib (k : ℕ) : #{i ∈ s | κ i = k} ≤ h :=
      (card_le_card (filter_subset_filter _ (subset_insert a s))).trans (hκ k)
    rw [card_insert_of_notMem ha, sum_range_succ, sum_insert ha, add_comm (κ a)]
    refine add_le_add (ih hfib) ?_
    -- The `#s + 1` elements of `insert a s` take values in `{0, …, κ a}`, each at most `h` times.
    have himage : (insert a s).image κ ⊆ range (κ a + 1) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
      rw [mem_range, Nat.lt_succ_iff]
      rcases mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact hmax x hx
    have hcard : #s + 1 ≤ h * (κ a + 1) := by
      calc #s + 1 = #(insert a s) := (card_insert_of_notMem ha).symm
        _ ≤ h * #((insert a s).image κ) := card_le_mul_card_image _ h fun k _ ↦ hκ k
        _ ≤ h * (κ a + 1) := by
          simpa using Nat.mul_le_mul_left h (card_le_card himage)
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp
    · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hh).2
        ((Nat.lt_succ_self _).trans_le (hcard.trans_eq (mul_comm _ _))))

/-- **The filling sum is at least quadratic.** For `0 < h`,
`L (L - h) ≤ 2 h ∑ i ∈ range L, i / h`; for `h = 1` this is `L (L - 1) ≤ 2 ∑ i ∈ range L, i`. -/
theorem mul_sub_le_two_mul_mul_sum_range_div {h : ℕ} (hh : 0 < h) (L : ℕ) :
    L * (L - h) ≤ 2 * h * ∑ i ∈ range L, i / h := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases le_or_gt L h with hL | hL
    · simp [Nat.sub_eq_zero_of_le hL]
    -- Write `L = h + L'`; the first `h` terms vanish and the others are `1 + i / h`.
    obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_lt hL
    have hsum : ∑ i ∈ range (h + (L' + 1)), i / h = ∑ i ∈ range (L' + 1), i / h + (L' + 1) := by
      rw [sum_range_add, sum_eq_zero fun i hi ↦ Nat.div_eq_of_lt (mem_range.1 hi), zero_add,
        sum_congr rfl fun i _ ↦ by rw [add_comm h i, Nat.add_div_right i hh], sum_add_distrib,
        sum_const, card_range, Nat.nsmul_eq_mul, mul_one]
    have hrec := ih (L' + 1) (by omega)
    rw [show h + L' + 1 = h + (L' + 1) by omega, hsum, Nat.add_sub_cancel_left, mul_add]
    have hsplit : (L' + 1) * (L' + 1) ≤ (L' + 1) * (L' + 1 - h) + (L' + 1) * h := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    nlinarith

end Finset
