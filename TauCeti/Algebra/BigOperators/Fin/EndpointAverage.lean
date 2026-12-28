/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field

import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Fin

/-!
# Sums of endpoint averages against increments

For a finite sequence `x₀, …, xₙ` the product of the average of two neighbours and their difference
is half the difference of their squares. So the sum of these products telescopes to
`(xₙ ^ 2 - x₀ ^ 2) / 2`. These are the trapezoidal sums for the integral of `x` against itself.

## Main results

* `Fin.sum_univ_add_div_two_mul_sub`: the value of the sum.
-/

public section

namespace Fin

/-- The sum of the averages of neighbouring terms times their differences telescopes to half the
difference of the squares of the last and the first term. -/
theorem sum_univ_add_div_two_mul_sub {K : Type*} [Field K] {n : ℕ} (x : Fin (n + 1) → K) :
    ∑ i : Fin n, (x i.castSucc + x i.succ) / 2 * (x i.succ - x i.castSucc) =
      (x (last n) ^ 2 - x 0 ^ 2) / 2 := by
  rw [← sum_univ_succ_sub_castSucc (fun i ↦ x i ^ 2), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end Fin
