/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Positivity after adding quadratic penalties

A lower bound by a negative square and a mixed term gives strict positivity
after adding sufficiently large multiples of the two squares.
-/

public section

namespace TauCeti

/-- If `q` is bounded below by `-C * w ^ 2 - C * u * w`, a positive coefficient `δ`
on `u ^ 2` and a coefficient `α > C + C ^ 2 / (2 * δ)` on `w ^ 2` make the sum
strictly positive whenever at least one of the two variables is nonzero. -/
theorem add_mul_sq_add_mul_sq_pos_of_quadratic_lower_bound
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {q u w C α δ : R} (hδ : 0 < δ)
    (hα : C + C ^ 2 / (2 * δ) < α) (hlower : -C * w ^ 2 - C * u * w ≤ q)
    (hnonzero : u ≠ 0 ∨ w ≠ 0) : 0 < q + α * w ^ 2 + δ * u ^ 2 := by
  have hgap : C ^ 2 < (α - C) * (2 * δ) :=
    (div_lt_iff₀ (mul_pos (by norm_num) hδ)).mp (by linarith only [hα])
  have hbound : (2 * δ * (α - C) - C ^ 2) * w ^ 2 + δ ^ 2 * u ^ 2 ≤
      2 * δ * (q + α * w ^ 2 + δ * u ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hlower hδ.le
    nlinarith only [h, sq_nonneg (δ * u - C * w)]
  have hcoef : 0 < 2 * δ * (α - C) - C ^ 2 := by linarith only [hgap]
  have hpositive : 0 < (2 * δ * (α - C) - C ^ 2) * w ^ 2 + δ ^ 2 * u ^ 2 := by
    rcases hnonzero with hu | hw
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hcoef.le (sq_nonneg _))
        (mul_pos (sq_pos_of_pos hδ) (sq_pos_of_ne_zero hu))
    · exact add_pos_of_pos_of_nonneg (mul_pos hcoef (sq_pos_of_ne_zero hw))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact pos_of_mul_pos_right (hpositive.trans_le hbound) (by positivity)

end TauCeti
