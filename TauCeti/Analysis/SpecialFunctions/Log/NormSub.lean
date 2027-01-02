/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# The logarithm of the norm of a difference

The weight `1 + ‖x‖` is submultiplicative (`TauCeti.one_add_norm_add_le`), so its logarithm is
subadditive, and `log ‖x - y‖ ≤ log (1 + ‖x‖) + log (1 + ‖y‖)`. This bounds the growth at infinity
of the logarithmic kernel `log ‖x - y‖` by logarithmic moments of the two points.

## Main results

* `TauCeti.log_norm_sub_le`: `log ‖x - y‖ ≤ log (1 + ‖x‖) + log (1 + ‖y‖)`.
-/

public section

namespace TauCeti

/-- The logarithm of a distance is at most the sum of the logarithmic weights of the two points:
`log ‖x - y‖ ≤ log (1 + ‖x‖) + log (1 + ‖y‖)`. This includes `‖x - y‖ = 0`, where the left-hand
side is `0`. -/
theorem log_norm_sub_le {E : Type*} [SeminormedAddGroup E] (x y : E) :
    Real.log ‖x - y‖ ≤ Real.log (1 + ‖x‖) + Real.log (1 + ‖y‖) := by
  have h := one_add_norm_add_le x (-y)
  rw [norm_neg, ← sub_eq_add_neg] at h
  rw [← Real.log_mul (by positivity) (by positivity)]
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    exact Real.log_nonneg (by linarith)
  · exact Real.log_le_log h0 (by linarith)

end TauCeti
