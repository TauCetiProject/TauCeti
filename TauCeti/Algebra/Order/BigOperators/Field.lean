/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.BigOperators.Ring.Finset

/-!
# Inequalities for quotients by finite sums

## Bergström's inequality with weights that may vanish

Bergström's inequality (also called Sedrakyan's or Titu's lemma)
`(∑ a i) ^ 2 / ∑ b i ≤ ∑ a i ^ 2 / b i` is `Finset.sq_sum_div_le_sum_sq_div` for positive weights
`b i`, and `TauCeti.sq_sum_div_eq_sum_sq_div_iff` is its equality case. Over the
same linearly ordered semifields both hold for nonnegative weights, if `a i = 0` wherever `b i = 0`.
This is the form needed when the weights are sample sizes, some of which may be zero.

## Normalised families

Dividing a nonnegative family by its sum is stable: if two families differ by at most `C` in every
entry, and in at most `m` entries at all, then the normalised families differ by at most
`(m + 1) * C`, provided one sum is at least `1`. Applied to the values of finitely many cutoff
functions at two points, this bounds the Lipschitz constants of a normalised partition of unity.

## Main results

* `Finset.sq_sum_div_le_sum_sq_div_of_nonneg`: Bergström's inequality.
* `Finset.sq_sum_div_eq_sum_sq_div_iff_of_nonneg`: equality holds if and only if
  `b i * ∑ a j = (∑ b j) * a i` for every `i`.
* `Finset.abs_div_sum_sub_div_sum_le`: the bound for the difference of two normalised families.

The first two follow from the results for positive weights, applied to the indices with `b i ≠ 0`.
Over a field, `Finset.sum_sq_div_sub_sq_sum_div` is the formula for the difference of the two sides
of Bergström's inequality.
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

/-- **Stability of normalisation.** Let `b` be nonnegative, let the sum of `a` be at least `1`, and
let `a` and `b` differ by at most `C` in every entry and agree outside a finite set `t`. Then the
quotients of `a` and `b` by their sums differ by at most `(#t + 1) * C` in every entry. -/
theorem abs_div_sum_sub_div_sum_le {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {s t : Finset ι} {a b : ι → K} {C : K} (hb : ∀ i ∈ s, 0 ≤ b i) (ha : 1 ≤ ∑ i ∈ s, a i)
    (ht : ∀ i ∈ s, i ∉ t → a i = b i) (hC : ∀ i ∈ s, |a i - b i| ≤ C) {j : ι} (hj : j ∈ s) :
    |a j / ∑ i ∈ s, a i - b j / ∑ i ∈ s, b i| ≤ (#t + 1) * C := by
  classical
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC j hj)
  have hsum : |∑ i ∈ s, a i - ∑ i ∈ s, b i| ≤ #t * C := by
    rw [← sum_sub_distrib, ← sum_filter_of_ne (p := (· ∈ t)) fun i hi h ↦
      by_contra fun hit ↦ h (sub_eq_zero.2 (ht i hi hit))]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_card_nsmul _ _ C fun i hi ↦ hC i (mem_filter.1 hi).1).trans ?_)
    rw [nsmul_eq_mul]
    gcongr
    exact fun i hi ↦ (mem_filter.1 hi).2
  have hb₀ := sum_nonneg hb
  have hq₀ : 0 ≤ b j / ∑ i ∈ s, b i := div_nonneg (hb j hj) hb₀
  have hq₁ : b j / ∑ i ∈ s, b i ≤ 1 := div_le_one_of_le₀ (single_le_sum hb hj) hb₀
  have hq : b j / (∑ i ∈ s, b i) * ∑ i ∈ s, b i = b j :=
    div_mul_cancel_of_imp fun h ↦ (sum_eq_zero_iff_of_nonneg hb).1 h j hj
  have ha₀ : 0 < ∑ i ∈ s, a i := one_pos.trans_le ha
  have heq : a j / ∑ i ∈ s, a i - b j / ∑ i ∈ s, b i =
      (a j - b j - b j / (∑ i ∈ s, b i) * (∑ i ∈ s, a i - ∑ i ∈ s, b i)) / ∑ i ∈ s, a i := by
    rw [mul_sub, hq, eq_div_iff ha₀.ne', sub_mul, div_mul_cancel₀ _ ha₀.ne']
    ring
  rw [heq, abs_div, abs_of_pos ha₀]
  refine (div_le_self (abs_nonneg _) ha).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul, abs_of_nonneg hq₀]
  calc _ ≤ C + 1 * (#t * C) :=
        add_le_add (hC j hj) (mul_le_mul hq₁ hsum (abs_nonneg _) zero_le_one)
    _ = _ := by ring

end Finset
