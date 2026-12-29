/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# A bound on triple traces in `SL(2, ℝ)`

The three-generator Fricke relations bound a triple trace from the three single traces and the
three pair traces.

## Main result

* `Matrix.SpecialLinearGroup.abs_trace_mul_mul_le_fin_two`: a uniform bound on the absolute
  trace of a triple product.
-/

public section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- If the absolute traces of `A`, `B`, `C`, `A * B`, `B * C` and `A * C` are at most `R`,
then the absolute trace of `A * B * C` is at most `6 * R ^ 2 + 4 * R ^ 3 + 4`.
The Fricke product relation applies when the absolute trace of `A * C * B` is at least one.
For a smaller reversed trace, subtract it from the Fricke sum relation. -/
theorem abs_trace_mul_mul_le_fin_two (A B C : SL(2, ℝ)) {R : ℝ}
    (hA : |A.val.trace| ≤ R) (hB : |B.val.trace| ≤ R) (hC : |C.val.trace| ≤ R)
    (hAB : |(A * B).val.trace| ≤ R) (hBC : |(B * C).val.trace| ≤ R)
    (hAC : |(A * C).val.trace| ≤ R) :
    |(A * B * C).val.trace| ≤ 6 * R ^ 2 + 4 * R ^ 3 + 4 := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hA
  have hPair {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) : |x * y| ≤ R ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hx hy (abs_nonneg _) hR
  have hTriple {x y z : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R) :
      |x * y * z| ≤ R ^ 3 := by
    rw [abs_mul, pow_succ]
    exact mul_le_mul (hPair hx hy) hz (abs_nonneg _) (sq_nonneg R)
  have hSquare {x : ℝ} (hx : |x| ≤ R) : |x ^ 2| ≤ R ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  by_cases hReverse : 1 ≤ |(A * C * B).val.trace|
  · calc
      |(A * B * C).val.trace| ≤ |(A * B * C).val.trace| * |(A * C * B).val.trace| :=
        le_mul_of_one_le_right (abs_nonneg _) hReverse
      _ = |(A * B * C).val.trace * (A * C * B).val.trace| := (abs_mul _ _).symm
      _ ≤ _ := by
        rw [trace_mul_mul_mul_trace_mul_mul_fin_two]
        grw [abs_sub, abs_add_le, abs_sub, abs_sub, abs_sub,
          abs_add_le, abs_add_le, abs_add_le, abs_add_le, abs_add_le,
          hSquare hA, hSquare hB, hSquare hC, hSquare hAB, hSquare hBC, hSquare hAC,
          hTriple hA hB hAB, hTriple hB hC hBC, hTriple hA hC hAC, hTriple hAB hBC hAC]
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        linarith only
  · calc
      |(A * B * C).val.trace| =
          |(A * B * C).val.trace + (A * C * B).val.trace - (A * C * B).val.trace| := by
        rw [add_sub_cancel_right]
      _ ≤ |(A * B * C).val.trace + (A * C * B).val.trace| + |(A * C * B).val.trace| := abs_sub ..
      _ ≤ _ := by
        rw [trace_mul_mul_add_trace_mul_mul_fin_two]
        grw [abs_sub, abs_add_le, abs_add_le, hPair hA hBC, hPair hB hAC, hPair hC hAB,
          hTriple hA hB hC, le_of_not_ge hReverse]
        linarith only [sq_nonneg R, pow_nonneg hR 3]

end Matrix.SpecialLinearGroup
