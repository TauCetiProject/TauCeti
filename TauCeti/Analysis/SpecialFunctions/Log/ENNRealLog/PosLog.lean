/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The extended logarithm and the positive part of the logarithm

The extended logarithm of an extended norm, which is `-∞` at `0`, is at most the positive part of
the real logarithm of the norm: `TauCeti.ENNReal.log_enorm_le_posLog`.
-/

public section

namespace TauCeti.ENNReal

/-- The extended logarithm of the extended norm `‖x‖ₑ` is at most `log⁺ ‖x‖`. -/
theorem log_enorm_le_posLog {E : Type*} [SeminormedAddGroup E] (x : E) :
    ENNReal.log ‖x‖ₑ ≤ (Real.posLog ‖x‖ : EReal) := by
  rw [← ofReal_norm]
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rw [← hx, ENNReal.ofReal_zero, ENNReal.log_zero]
    exact bot_le
  · rw [ENNReal.log_ofReal_of_pos hx, Real.posLog_apply]
    exact EReal.coe_le_coe_iff.2 (le_max_right _ _)

end TauCeti.ENNReal
