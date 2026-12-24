/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.BigOperators.Field

/-!
# Bergström's inequality with weights that may vanish

Bergström's inequality (also called Sedrakyan's or Titu's lemma)
`(∑ a i) ^ 2 / ∑ b i ≤ ∑ a i ^ 2 / b i` is `Finset.sq_sum_div_le_sum_sq_div` for positive weights
`b i`, and `TauCeti.sq_sum_div_eq_sum_sq_div_iff` is its equality case. Over a linearly ordered
field both hold for nonnegative weights, if `a i = 0` wherever `b i = 0`. This is the form needed
when the weights are sample sizes, some of which may be zero.

## Main results

* `Finset.sq_sum_div_le_sum_sq_div_of_nonneg`: the inequality.
* `Finset.sq_sum_div_eq_sum_sq_div_iff_of_nonneg`: equality holds if and only if
  `b i * ∑ a j = (∑ b j) * a i` for every `i`.

Both follow from the formula `Finset.sum_sq_div_sub_sq_sum_div` for the difference of the two sides.
-/

public section

namespace Finset

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (s : Finset ι)
  {a b : ι → K}

/-- **Bergström's inequality** for nonnegative weights `b`, when `a` vanishes wherever `b` does. -/
theorem sq_sum_div_le_sum_sq_div_of_nonneg (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) ^ 2 / ∑ i ∈ s, b i ≤ ∑ i ∈ s, a i ^ 2 / b i := by
  rw [← sub_nonneg, sum_sq_div_sub_sq_sum_div s hab]
  exact sum_nonneg fun i hi ↦ div_nonneg (sq_nonneg _) (hb i hi)

/-- **Equality in Bergström's inequality** for nonnegative weights `b`, when `a` vanishes wherever
`b` does: it holds if and only if `a` is proportional to `b`. -/
theorem sq_sum_div_eq_sum_sq_div_iff_of_nonneg (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) ^ 2 / ∑ i ∈ s, b i = ∑ i ∈ s, a i ^ 2 / b i ↔
      ∀ i ∈ s, b i * ∑ j ∈ s, a j = (∑ j ∈ s, b j) * a i := by
  rw [eq_comm, ← sub_eq_zero, sum_sq_div_sub_sq_sum_div s hab,
    sum_eq_zero_iff_of_nonneg fun i hi ↦ div_nonneg (sq_nonneg _) (hb i hi)]
  refine forall₂_congr fun i hi ↦ ?_
  rcases eq_or_ne (b i) 0 with h0 | h0
  · simp [h0, hab i hi h0]
  have hB : ∑ j ∈ s, b j ≠ 0 := fun h ↦ h0 ((sum_eq_zero_iff_of_nonneg hb).1 h i hi)
  rw [div_eq_zero_iff, or_iff_left h0, pow_eq_zero_iff two_ne_zero, sub_eq_zero, div_mul_eq_mul_div,
    eq_div_iff hB, eq_comm, mul_comm (a i), mul_comm (b i)]

end Finset
