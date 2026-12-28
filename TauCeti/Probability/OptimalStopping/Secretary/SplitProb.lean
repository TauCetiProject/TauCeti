/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The probability that two candidates are split by a time

When `n ≥ 2` candidates arrive in uniformly random order and `r ≤ n`, the probability that the first
of two given candidates is among the first `r` arrivals and the second is not is
$$V(r) = \frac{r (n - r)}{n (n - 1)}.$$
This file defines this number, `TauCeti.secretarySplitProb n r`, by the formula. The continuation
values of the postdoc problem are values of `V`, and those of the best-or-worst problem are values
of `2 V`; both problems have their optimal threshold at `⌊n/2⌋`, where `V` is greatest.

## Main definitions

* `TauCeti.secretarySplitProb n r`: the number `r (n - r) / (n (n - 1))`.

## Main results

* `TauCeti.secretarySplitProb_le_half`: among the numbers `V r` with `r ≤ n`, the greatest is
  `V ⌊n/2⌋`.
-/

public section

namespace TauCeti

variable {n r : ℕ}

/-- The number `r (n - r) / (n (n - 1))`. For `n ≥ 2` candidates in uniformly random order and
`r ≤ n`, it is the probability that the first of two given candidates is among the first `r`
arrivals and the second is not. -/
noncomputable def secretarySplitProb (n r : ℕ) : ℝ := r * (n - r) / (n * (n - 1))

/-- The defining formula of `TauCeti.secretarySplitProb`. -/
theorem secretarySplitProb_def (n r : ℕ) :
    secretarySplitProb n r = r * (n - r) / (n * (n - 1)) :=
  (rfl)

/-- Two candidates are not split before the first arrival. -/
@[simp]
theorem secretarySplitProb_zero (n : ℕ) : secretarySplitProb n 0 = 0 := by
  simp [secretarySplitProb_def]

/-- Two candidates are not split once all have arrived. -/
@[simp]
theorem secretarySplitProb_self (n : ℕ) : secretarySplitProb n n = 0 := by
  simp [secretarySplitProb_def]

/-- The formula with a natural number subtraction. -/
theorem secretarySplitProb_eq_natCast_sub (hr : r ≤ n) :
    secretarySplitProb n r = (r : ℝ) * ((n - r : ℕ) : ℝ) / (n * (n - 1)) := by
  rw [secretarySplitProb_def, Nat.cast_sub hr]

/-- For `r ≤ n` the number `V r` is nonnegative, as a probability should be. -/
theorem secretarySplitProb_nonneg (hr : r ≤ n) : 0 ≤ secretarySplitProb n r := by
  rw [secretarySplitProb_eq_natCast_sub hr]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h : (1 : ℝ) ≤ n := mod_cast hn
  exact div_nonneg (by positivity) (mul_nonneg n.cast_nonneg (sub_nonneg.2 h))

/-- Among the numbers `V r` with `r ≤ n`, the greatest is `V ⌊n/2⌋`. -/
theorem secretarySplitProb_le_half (hr : r ≤ n) :
    secretarySplitProb n r ≤ secretarySplitProb n (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.1 hr]
  have h : (1 : ℝ) ≤ n := mod_cast hn
  rw [secretarySplitProb_def, secretarySplitProb_def]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg n.cast_nonneg (sub_nonneg.2 h))
  -- The difference of the numerators is `(⌊n/2⌋ - r) (n - ⌊n/2⌋ - r)`.
  suffices 0 ≤ (((n / 2 : ℕ) : ℝ) - r) * (n - (n / 2 : ℕ) - r) by linarith
  rcases le_or_gt r (n / 2) with h2 | h2
  · have h3 : (r : ℝ) ≤ (n / 2 : ℕ) := mod_cast h2
    have h4 : (r : ℝ) + (n / 2 : ℕ) ≤ n := by exact_mod_cast (by omega : r + n / 2 ≤ n)
    exact mul_nonneg (by linarith) (by linarith)
  · have h3 : ((n / 2 : ℕ) : ℝ) ≤ r := mod_cast h2.le
    have h4 : (n : ℝ) ≤ r + (n / 2 : ℕ) := by exact_mod_cast (by omega : n ≤ r + n / 2)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

end TauCeti
