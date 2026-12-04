/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reals below `e⁻¹`

A real number `x < e⁻¹` is less than `1`, and for `0 < x < e⁻¹` its logarithm satisfies
`1 ≤ -log x`. These facts normalise asymptotic statements for small tolerances `ε ∈ (0, e⁻¹)`.

## Main results

* `Real.lt_one_of_lt_exp_neg_one`: `x < e⁻¹` implies `x < 1`.
* `Real.one_le_neg_log_of_lt_exp_neg_one`: `0 < x < e⁻¹` implies `1 ≤ -log x`.
-/

public section

namespace Real

/-- A real number below `exp (-1)` is below `1`. -/
theorem lt_one_of_lt_exp_neg_one {x : ℝ} (hx : x < exp (-1)) : x < 1 :=
  hx.trans (exp_lt_one_iff.mpr (by norm_num))

/-- For `0 < x < exp (-1)` the logarithm satisfies `1 ≤ -log x`. -/
theorem one_le_neg_log_of_lt_exp_neg_one {x : ℝ} (hx0 : 0 < x) (hx : x < exp (-1)) :
    1 ≤ -log x := by
  linarith [(log_lt_iff_lt_exp hx0).mpr hx]

end Real
