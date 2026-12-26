/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The distance between a sum and a partial sum

Let `f` be a summable family in a seminormed group. If `f` is bounded in norm by a real family `g`
outside a finite set `s`, and `g` is nonnegative on `s`, then the partial sum of `f` over `s`
differs from the sum of `f` by at most the sum of `g` (`HasSum.norm_sub_sum_le_of_bounded`). This
extends Mathlib's `HasSum.norm_le_of_bounded`, the case where `s` is empty.
-/

public section

/-- If `‖f i‖ ≤ g i` for all `i` outside a finite set `s`, and `0 ≤ g i` for all `i` in `s`, then
the sum of `f` differs from its partial sum over `s` by at most the sum of `g`. -/
theorem HasSum.norm_sub_sum_le_of_bounded {ι E : Type*} [SeminormedAddCommGroup E] {f : ι → E}
    {g : ι → ℝ} {a : E} {b : ℝ} (hf : HasSum f a) (hg : HasSum g b) {s : Finset ι}
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∉ s, ‖f i‖ ≤ g i) : ‖a - ∑ i ∈ s, f i‖ ≤ b := by
  classical
  have hs : HasSum (fun i ↦ if i ∈ s then f i else 0) (∑ i ∈ s, f i) := by
    simpa using hasSum_sum_of_ne_finset_zero (s := s) (f := fun i ↦ if i ∈ s then f i else 0)
      fun i hi ↦ by simp [hi]
  refine (hf.sub hs).norm_le_of_bounded hg fun i ↦ ?_
  by_cases hi : i ∈ s
  · simpa [hi] using hg0 i hi
  · simpa [hi] using h i hi
