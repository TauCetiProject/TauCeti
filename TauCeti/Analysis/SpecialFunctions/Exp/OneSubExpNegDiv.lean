/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential

/-!
# A bound on `(1 - exp (-t)) / t`

For `t > 0` the quotient `(1 - exp (-t)) / t` is smaller than both `1` and `1 / t`. It is the mean
of `exp (-s)` over `0 ≤ s ≤ t`, and the constant in the increment bound for the solution of the
Stein equation of the Poisson law of rate `t`.

## Main results

* `Real.one_sub_exp_neg_div_lt_min`: `(1 - exp (-t)) / t < min 1 (1 / t)` for `0 < t`.
-/

public section

namespace Real

/-- `(1 - exp (-t)) / t` is strictly smaller than `min 1 (1 / t)` for `0 < t`. -/
theorem one_sub_exp_neg_div_lt_min {t : ℝ} (ht : 0 < t) :
    (1 - exp (-t)) / t < min 1 (1 / t) := by
  rw [lt_min_iff, div_lt_one ht, div_lt_div_iff_of_pos_right ht]
  exact ⟨by linarith [one_sub_lt_exp_neg ht.ne'], by linarith [exp_pos (-t)]⟩

end Real
