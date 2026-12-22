/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic.Linarith

/-!
# Power bound for the norm of a midpoint

The nonnegative real power of a midpoint's norm is bounded by the sum of the same powers
of its endpoints' norms. The bound also holds for exponents below one.
-/

public section

namespace TauCeti

/-- A nonnegative power of the norm of a midpoint is at most the sum of the corresponding
powers of its endpoints' norms. -/
theorem norm_midpoint_rpow_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) {r : ℝ} (hr : 0 ≤ r) :
    ‖midpoint ℝ x y‖ ^ r ≤ ‖x‖ ^ r + ‖y‖ ^ r := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  have hle : ‖(2⁻¹ : ℝ) • (x + y)‖ ≤ max ‖x‖ ‖y‖ := by
    rw [norm_smul, norm_inv, Real.norm_two]
    linarith [norm_add_le x y, le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hle hr
  rcases max_choice ‖x‖ ‖y‖ with h | h <;> rw [h] at hpow <;>
    linarith [Real.rpow_nonneg (norm_nonneg x) r, Real.rpow_nonneg (norm_nonneg y) r]

end TauCeti
