/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Absorbing a quadratic factor by doubling an exponential rate

A bound `exp (π L)` times a quadratic polynomial in `L` is simplified by doubling the exponential
rate, since `3 L ≤ exp (π L)`. This file records an explicit form of this comparison for `1 ≤ L`.

## Main results

* `TauCeti.exp_pi_mul_mul_sq_add_one_le_mul_exp_two_pi_mul`:
  `exp (π L) (e + 1 / π) (4 L² + 1) ≤ 10 L exp (2 π L)` for `1 ≤ L`.
-/

public section

open scoped Real

namespace TauCeti

/-- `exp (π L) (e + 1 / π) (4 L² + 1) ≤ 10 L exp (2 π L)` for `1 ≤ L`. The inequality fails at
`L = 0`, where the right-hand side vanishes. -/
theorem exp_pi_mul_mul_sq_add_one_le_mul_exp_two_pi_mul {L : ℝ} (hL : 1 ≤ L) :
    Real.exp (π * L) * ((Real.exp 1 + 1 / π) * (4 * L ^ 2 + 1)) ≤
      10 * L * Real.exp (2 * π * L) := by
  have he : Real.exp 1 + 1 / π ≤ 4 := by
    have h : 1 / π ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three])
    linarith [Real.exp_one_lt_three]
  have hexp : 3 * L ≤ Real.exp (π * L) :=
    calc 3 * L ≤ π * L := by gcongr; exact Real.pi_gt_three.le
      _ ≤ Real.exp (π * L) := by linarith [Real.add_one_le_exp (π * L)]
  calc Real.exp (π * L) * ((Real.exp 1 + 1 / π) * (4 * L ^ 2 + 1))
      ≤ Real.exp (π * L) * (4 * (4 * L ^ 2 + 1)) := by gcongr
    _ ≤ Real.exp (π * L) * (10 * L * (3 * L)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
    _ ≤ Real.exp (π * L) * (10 * L * Real.exp (π * L)) := by gcongr
    _ = 10 * L * Real.exp (2 * π * L) := by
        rw [mul_assoc 2, two_mul, Real.exp_add]
        ring

end TauCeti
