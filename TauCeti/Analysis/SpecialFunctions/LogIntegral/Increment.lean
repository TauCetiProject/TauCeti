/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# Increments of the offset logarithmic integral

For endpoints `a, b > 1`, `TauCeti.Real.le_logIntegral_sub_logIntegral` bounds the change in
`Li` from `a` to `b` below by `(b - a) / log b`. This compares the change in the main term of
a prime count with the errors at its two endpoints.
-/

public section

namespace TauCeti.Real

/-- For `a, b > 1`, the change in the offset logarithmic integral from `a` to `b` is
at least `(b - a) / log b`. -/
theorem le_logIntegral_sub_logIntegral {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (b - a) / Real.log b ≤ logIntegral b - logIntegral a := by
  rw [logIntegral_sub_logIntegral_eq_integral_inv_log ha hb]
  rcases le_total a b with hab | hba
  · simpa only [pow_one] using le_integral_inv_log_pow 1 ha hab
  · rw [intervalIntegral.integral_symm, le_neg, ← neg_div, neg_sub]
    simpa only [pow_one] using integral_inv_log_pow_le 1 hb hba

end TauCeti.Real
