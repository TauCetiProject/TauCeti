/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs

/-!
# Positive and negative parts of a rational number

`Rat.toNNRat` truncates a rational number at zero. A rational number is the difference of the
truncations of itself and of its opposite. This writes an inequality with rational coefficients as
one between expressions with nonnegative rational coefficients.
-/

public section

namespace Rat

/-- A rational number is the difference of its positive and negative parts. -/
theorem coe_toNNRat_sub_coe_toNNRat_neg (q : ℚ) : (q.toNNRat : ℚ) - (-q).toNNRat = q := by
  rcases le_total 0 q with hq | hq
  · rw [coe_toNNRat q hq, toNNRat_of_nonpos (neg_nonpos.2 hq), NNRat.coe_zero, sub_zero]
  · rw [coe_toNNRat _ (neg_nonneg.2 hq), toNNRat_of_nonpos hq, NNRat.coe_zero, zero_sub, neg_neg]

end Rat
