/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bergström's inequality with weights that may vanish

Bergström's inequality (also called Sedrakyan's or Titu's lemma)
`(∑ a i) ^ 2 / ∑ b i ≤ ∑ a i ^ 2 / b i` is `Finset.sq_sum_div_le_sum_sq_div` for positive weights
`b i`, and `TauCeti.sq_sum_div_eq_sum_sq_div_iff` is its equality case. Over the
same linearly ordered semifields both hold for nonnegative weights, if `a i = 0` wherever `b i = 0`.
This is the form needed when the weights are sample sizes, some of which may be zero.

## Main results

* `Finset.sq_sum_div_le_sum_sq_div_of_nonneg`: the inequality.
* `Finset.sq_sum_div_eq_sum_sq_div_iff_of_nonneg`: equality holds if and only if
  `b i * ∑ a j = (∑ b j) * a i` for every `i`.

Both follow from the results for positive weights, applied to the indices with `b i ≠ 0`. Over a
field, `Finset.sum_sq_div_sub_sq_sum_div` is the formula for the difference of the two sides.
-/

public section

namespace Finset

variable {ι K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [ExistsAddOfLE K]
  (s : Finset ι) {a b : ι → K}

/-- **Bergström's inequality** for nonnegative weights `b`, when `a` vanishes wherever `b` does. -/
theorem sq_sum_div_le_sum_sq_div_of_nonneg (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) ^ 2 / ∑ i ∈ s, b i ≤ ∑ i ∈ s, a i ^ 2 / b i := by
  have h := sq_sum_div_le_sum_sq_div (s.filter (b · ≠ 0)) a fun i hi ↦
    (hb i (mem_filter.1 hi).1).lt_of_ne' (mem_filter.1 hi).2
  rwa [sum_filter_of_ne fun i hi ↦ mt (hab i hi), sum_filter_of_ne fun _ _ ↦ id,
    sum_filter_of_ne fun i _ ↦ mt fun h0 ↦ by rw [h0, div_zero]] at h

/-- **Equality in Bergström's inequality** for nonnegative weights `b`, when `a` vanishes wherever
`b` does: it holds if and only if `a` is proportional to `b`. -/
theorem sq_sum_div_eq_sum_sq_div_iff_of_nonneg (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) ^ 2 / ∑ i ∈ s, b i = ∑ i ∈ s, a i ^ 2 / b i ↔
      ∀ i ∈ s, b i * ∑ j ∈ s, a j = (∑ j ∈ s, b j) * a i := by
  have h := TauCeti.sq_sum_div_eq_sum_sq_div_iff (s := s.filter (b · ≠ 0)) (a := a) (b := b)
    fun i hi ↦ (hb i (mem_filter.1 hi).1).lt_of_ne' (mem_filter.1 hi).2
  rw [sum_filter_of_ne fun i hi ↦ mt (hab i hi), sum_filter_of_ne fun _ _ ↦ id,
    sum_filter_of_ne fun i _ ↦ mt fun h0 ↦ by rw [h0, div_zero]] at h
  rw [h]
  constructor
  · rintro ⟨c, hc⟩
    have hc' (i : ι) (hi : i ∈ s) : a i = c * b i := by
      rcases eq_or_ne (b i) 0 with h0 | h0
      · rw [hab i hi h0, h0, mul_zero]
      · exact hc i (mem_filter.2 ⟨hi, h0⟩)
    intro i hi
    rw [sum_congr rfl hc', ← mul_sum, hc' i hi]
    ring
  · intro hprop
    refine ⟨(∑ j ∈ s, a j) / ∑ j ∈ s, b j, fun i hi ↦ ?_⟩
    obtain ⟨hi, h0⟩ := mem_filter.1 hi
    have hB : ∑ j ∈ s, b j ≠ 0 := fun h ↦ h0 ((sum_eq_zero_iff_of_nonneg hb).1 h i hi)
    rw [div_mul_eq_mul_div, eq_div_iff hB, mul_comm (a i), ← hprop i hi, mul_comm]

end Finset
