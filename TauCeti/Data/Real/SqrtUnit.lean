/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Positive square roots as real units

The positive square root `√Q` of a positive real as an element of `ℝˣ`, with its
coercion, positivity and square laws, for building unit parameters from positive reals.
-/

public section

namespace Real

/-- The positive square root of a positive real number, as a unit. -/
noncomputable def sqrtUnit {Q : ℝ} (hQ : 0 < Q) : ℝˣ :=
  Units.mk0 (Real.sqrt Q) (Real.sqrt_pos.mpr hQ).ne'

/-- The underlying real number of the square-root unit. -/
@[simp]
theorem coe_sqrtUnit {Q : ℝ} (hQ : 0 < Q) : (sqrtUnit hQ : ℝ) = Real.sqrt Q := by simp [sqrtUnit]

/-- The square-root unit has positive underlying real value. -/
theorem sqrtUnit_pos {Q : ℝ} (hQ : 0 < Q) : 0 < (sqrtUnit hQ : ℝ) :=
  Real.sqrt_pos.mpr hQ

/-- Squaring the square-root unit recovers the original real number. -/
theorem sqrtUnit_sq {Q : ℝ} (hQ : 0 < Q) : (sqrtUnit hQ : ℝ) ^ 2 = Q :=
  Real.sq_sqrt hQ.le

/-- The positive square root of the square of a positive real unit is that unit. -/
@[simp]
theorem sqrtUnit_sq_eq {q : ℝˣ} (hq : 0 < (q : ℝ)) :
    sqrtUnit (sq_pos_of_pos hq) = q :=
  Units.ext ((coe_sqrtUnit _).trans (Real.sqrt_sq hq.le))

end Real
