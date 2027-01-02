/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sum and product bounds for nonnegative real numbers

By the inequality of arithmetic and geometric means, `n` positive real numbers whose product is at
least `1` have sum at least `n`, and equality holds only if they are all equal to `1`. This is the
form of the inequality used for the conjugates of algebraic integers, whose norm is a nonzero
integer. It is stated for multisets, so that it applies to the roots of a polynomial with
multiplicity.

For likelihood ratios we also use the converse bound. If `n` nonnegative numbers sum to at
most `n`, their product is at most `1`, with equality only when each number is `1`.

## Main results

* `Multiset.card_le_sum_of_one_le_prod`: the inequality.
* `Multiset.sum_eq_card_iff_of_one_le_prod`: the equality case.
* `Multiset.prod_le_one_of_sum_le_card`, `Finset.prod_le_one_of_sum_le_card`: the product bound
  and equality case for multisets and indexed families.
-/

public section

namespace Multiset

variable {s : Multiset ℝ}

/-- The sum of the numbers `x - 1`. -/
private theorem sum_map_sub_one (s : Multiset ℝ) :
    (s.map fun x ↦ x - 1).sum = s.sum - s.card := by
  rw [sum_map_sub, map_id', map_const', sum_replicate, nsmul_one]

/-- A product of at least `1` excludes zero factors. This suffices for the sum of the real
logarithms to be nonnegative, even if some factors are negative. -/
private theorem sum_map_log_nonneg (hs : 1 ≤ s.prod) :
    0 ≤ (s.map Real.log).sum := by
  have hne : 0 ∉ s := fun h ↦ (zero_lt_one.trans_le hs).ne' (prod_eq_zero h)
  rw [← Real.log_multiset_prod fun _ hx h ↦ hne (h ▸ hx)]
  exact Real.log_nonneg hs

/-- **The inequality of arithmetic and geometric means at product `1`.** Positive real numbers whose
product is at least `1` have sum at least their number. -/
theorem card_le_sum_of_one_le_prod (hpos : ∀ x ∈ s, 0 < x) (hs : 1 ≤ s.prod) :
    (s.card : ℝ) ≤ s.sum := by
  have h : (s.map Real.log).sum ≤ (s.map fun x ↦ x - 1).sum :=
    sum_map_le_sum_map _ _ fun x hx ↦ Real.log_le_sub_one_of_pos (hpos x hx)
  rw [sum_map_sub_one] at h
  exact sub_nonneg.mp ((sum_map_log_nonneg hs).trans h)

/-- Positive real numbers whose product is at least `1` have sum equal to their number exactly when
they are all equal to `1`. -/
theorem sum_eq_card_iff_of_one_le_prod (hpos : ∀ x ∈ s, 0 < x) (hs : 1 ≤ s.prod) :
    s.sum = s.card ↔ ∀ x ∈ s, x = 1 := by
  refine ⟨fun h x hx ↦ by_contra fun hx1 ↦ ?_, fun h ↦ ?_⟩
  · have hlt : (s.map Real.log).sum < (s.map fun x ↦ x - 1).sum :=
      sum_lt_sum (fun y hy ↦ Real.log_le_sub_one_of_pos (hpos y hy))
        ⟨x, hx, Real.log_lt_sub_one_of_pos (hpos x hx) hx1⟩
    rw [sum_map_sub_one] at hlt
    exact (sub_pos.mp ((sum_map_log_nonneg hs).trans_lt hlt)).ne h.symm
  · rw [eq_replicate_card.2 h, sum_replicate, card_replicate, nsmul_one]

/-- Nonnegative entries with sum at most their number have product at most one,
with equality only when every entry is one. -/
theorem prod_le_one_of_sum_le_card (h0 : ∀ x ∈ s, 0 ≤ x) (h : s.sum ≤ (s.card : ℝ)) :
    s.prod ≤ 1 ∧ (s.prod = 1 → ∀ x ∈ s, x = 1) := by
  rcases lt_or_ge s.prod 1 with hlt | hp
  · exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
  have hpos : ∀ x ∈ s, 0 < x := by
    intro x hx
    refine (h0 x hx).lt_of_ne' fun hzero ↦ ?_
    exact (zero_lt_one.trans_le hp).ne' (prod_eq_zero (hzero ▸ hx))
  have hone := (sum_eq_card_iff_of_one_le_prod hpos hp).1
    (h.antisymm (card_le_sum_of_one_le_prod hpos hp))
  exact ⟨by rw [eq_replicate_card.2 hone, prod_replicate, one_pow], fun _ ↦ hone⟩

end Multiset

/-- A nonnegative family summing to at most the size of its index set has product at most
one, with equality only when each term is one. -/
theorem Finset.prod_le_one_of_sum_le_card {ι : Type*} {s : Finset ι} {r : ι → ℝ}
    (hr : ∀ i ∈ s, 0 ≤ r i) (h : ∑ i ∈ s, r i ≤ (s.card : ℝ)) :
    ∏ i ∈ s, r i ≤ 1 ∧ (∏ i ∈ s, r i = 1 → ∀ i ∈ s, r i = 1) := by
  simpa only [Finset.prod_map_val, Multiset.forall_mem_map_iff, Finset.mem_val] using
    (Multiset.prod_le_one_of_sum_le_card (s := s.val.map r)
      (by simpa only [Multiset.forall_mem_map_iff, Finset.mem_val] using hr)
      (by simpa only [Finset.sum_map_val, Multiset.card_map, Finset.card_val] using h))
