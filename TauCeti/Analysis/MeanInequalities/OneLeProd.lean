/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The sum of positive real numbers with product at least one

By the inequality of arithmetic and geometric means, `n` positive real numbers whose product is at
least `1` have sum at least `n`, and equality holds only if they are all equal to `1`. This is the
form of the inequality used for the conjugates of algebraic integers, whose norm is a nonzero
integer. It is stated for multisets, so that it applies to the roots of a polynomial with
multiplicity.

## Main results

* `Multiset.card_le_sum_of_one_le_prod`: the inequality.
* `Multiset.sum_eq_card_iff_of_one_le_prod`: the equality case.
-/

public section

namespace Multiset

variable {s : Multiset ℝ}

/-- The sum of the numbers `x - 1`. -/
private theorem sum_map_sub_one (s : Multiset ℝ) :
    (s.map fun x ↦ x - 1).sum = s.sum - s.card := by
  rw [sum_map_sub, map_id', map_const', sum_replicate, nsmul_one]

/-- The logarithms of positive real numbers with product at least `1` have nonnegative sum. -/
private theorem sum_map_log_nonneg (hpos : ∀ x ∈ s, 0 < x) (hs : 1 ≤ s.prod) :
    0 ≤ (s.map Real.log).sum := by
  rw [← Real.log_multiset_prod fun x hx ↦ (hpos x hx).ne']
  exact Real.log_nonneg hs

/-- **The inequality of arithmetic and geometric means at product `1`.** Positive real numbers whose
product is at least `1` have sum at least their number. -/
theorem card_le_sum_of_one_le_prod (hpos : ∀ x ∈ s, 0 < x) (hs : 1 ≤ s.prod) :
    (s.card : ℝ) ≤ s.sum := by
  have h : (s.map Real.log).sum ≤ (s.map fun x ↦ x - 1).sum :=
    sum_map_le_sum_map _ _ fun x hx ↦ Real.log_le_sub_one_of_pos (hpos x hx)
  rw [sum_map_sub_one] at h
  linarith [sum_map_log_nonneg hpos hs]

/-- Positive real numbers whose product is at least `1` have sum equal to their number exactly when
they are all equal to `1`. -/
theorem sum_eq_card_iff_of_one_le_prod (hpos : ∀ x ∈ s, 0 < x) (hs : 1 ≤ s.prod) :
    s.sum = s.card ↔ ∀ x ∈ s, x = 1 := by
  refine ⟨fun h x hx ↦ by_contra fun hx1 ↦ ?_, fun h ↦ ?_⟩
  · have hlt : (s.map Real.log).sum < (s.map fun x ↦ x - 1).sum :=
      sum_lt_sum (fun y hy ↦ Real.log_le_sub_one_of_pos (hpos y hy))
        ⟨x, hx, Real.log_lt_sub_one_of_pos (hpos x hx) hx1⟩
    rw [sum_map_sub_one] at hlt
    linarith [sum_map_log_nonneg hpos hs]
  · rw [eq_replicate_card.2 h, sum_replicate, card_replicate, nsmul_one]

end Multiset
