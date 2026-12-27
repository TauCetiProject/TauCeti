/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Real.Sqrt

/-!
# Inequalities between squared extended norms

An estimate of an `L²` norm by integration gives an inequality `‖x‖ₑ ^ 2 ≤ C * ‖y‖ₑ ^ 2` in
`ℝ≥0∞`. This file turns it into the inequality `‖x‖ ≤ √C * ‖y‖` between real norms
(`TauCeti.norm_le_sqrt_mul_of_eNorm_sq_le`).
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

/-- An inequality between squared extended norms, with a finite constant `C`, gives the inequality
between the norms with the constant `√C`. -/
theorem norm_le_sqrt_mul_of_eNorm_sq_le {E F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F]
    {x : E} {y : F} {C : ℝ≥0} (h : ‖x‖ₑ ^ 2 ≤ C * ‖y‖ₑ ^ 2) : ‖x‖ ≤ √C * ‖y‖ := by
  have hreal : ‖x‖ ^ 2 ≤ C * ‖y‖ ^ 2 := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (by finiteness) h
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rwa [mul_pow, Real.sq_sqrt C.coe_nonneg]

end TauCeti
