/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# The information of an event as an extended logarithm

The information `TauCeti.atomInformation p` of an event of probability `p` is the image in
`[0, ∞]` of `-log p`, for the extended logarithm `ENNReal.log : ℝ≥0∞ → EReal`.
-/

public section

open scoped ENNReal

namespace TauCeti

/-- The information of `p` is `-log p`, for the extended logarithm, truncated to `[0, ∞]`. -/
theorem atomInformation_eq_toENNReal_neg_log (p : ℝ≥0∞) :
    atomInformation p = (-ENNReal.log p).toENNReal := by
  rcases eq_or_ne p 0 with rfl | h0
  · simp
  rcases eq_or_ne p ∞ with rfl | htop
  · simp [atomInformation_def]
  rw [atomInformation_of_ne_zero h0, ENNReal.log_pos_real h0 htop, ← EReal.coe_neg,
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]

end TauCeti
