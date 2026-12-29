/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# A bound on triple traces in `SL(2, K)`

Over a linearly ordered commutative ring, the three-generator Fricke relations bound a triple
trace from the three single traces and the three pair traces.

## Main result

* `Matrix.SpecialLinearGroup.abs_trace_mul_mul_le_fin_two`: a uniform bound on the absolute
  trace of a triple product.
-/

public section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- If the absolute traces of `A`, `B`, `C`, `A * B`, `B * C` and `A * C` are at most `R`,
then the absolute trace of `A * B * C` is at most `6 * R ^ 2 + 4 * R ^ 3 + 4`. -/
theorem abs_trace_mul_mul_le_fin_two {K : Type*} [CommRing K] [LinearOrder K]
    [IsOrderedRing K] (A B C : SL(2, K)) {R : K}
    (hA : |A.val.trace| ≤ R) (hB : |B.val.trace| ≤ R) (hC : |C.val.trace| ≤ R)
    (hAB : |(A * B).val.trace| ≤ R) (hBC : |(B * C).val.trace| ≤ R)
    (hAC : |(A * C).val.trace| ≤ R) :
    |(A * B * C).val.trace| ≤ 6 * R ^ 2 + 4 * R ^ 3 + 4 := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hA
  have hPair {x y : K} (hx : |x| ≤ R) (hy : |y| ≤ R) : |x * y| ≤ R ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hx hy (abs_nonneg _) hR
  have hTriple {x y z : K} (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R) :
      |x * y * z| ≤ R ^ 3 := by
    rw [abs_mul, pow_succ]
    exact mul_le_mul (hPair hx hy) hz (abs_nonneg _) (sq_nonneg R)
  have hSquare {x : K} (hx : |x| ≤ R) : |x ^ 2| ≤ R ^ 2 := by
    simpa only [pow_two] using hPair hx hx
  -- Use the Fricke product relation when the reversed triple trace has absolute value at
  -- least one, and the sum relation otherwise.
  by_cases hReverse : 1 ≤ |(A * C * B).val.trace|
  · calc
      |(A * B * C).val.trace| ≤ |(A * B * C).val.trace| * |(A * C * B).val.trace| :=
        le_mul_of_one_le_right (abs_nonneg _) hReverse
      _ = |(A * B * C).val.trace * (A * C * B).val.trace| := (abs_mul _ _).symm
      _ ≤ _ := by
        rw [trace_mul_mul_mul_trace_mul_mul_fin_two]
        repeat (first | grw [abs_add_le] | grw [abs_sub])
        rw [abs_of_nonneg (zero_le_four : (0 : K) ≤ 4)]
        grw [hSquare hA, hSquare hB, hSquare hC, hSquare hAB, hSquare hBC, hSquare hAC,
          hTriple hA hB hAB, hTriple hB hC hBC, hTriple hA hC hAC, hTriple hAB hBC hAC]
        exact le_of_eq (by ring)
  · calc
      |(A * B * C).val.trace| =
          |(A * B * C).val.trace + (A * C * B).val.trace - (A * C * B).val.trace| := by
        rw [add_sub_cancel_right]
      _ ≤ |(A * B * C).val.trace + (A * C * B).val.trace| + |(A * C * B).val.trace| := abs_sub ..
      _ ≤ _ := by
        rw [trace_mul_mul_add_trace_mul_mul_fin_two]
        repeat (first | grw [abs_add_le] | grw [abs_sub])
        grw [hPair hA hBC, hPair hB hAC, hPair hC hAB, hTriple hA hB hC, le_of_not_ge hReverse]
        calc
          _ ≤ _ + 3 * (R ^ 2 + R ^ 3 + 1) :=
            le_add_of_nonneg_right (mul_nonneg zero_le_three
              (add_nonneg (add_nonneg (sq_nonneg R) (pow_nonneg hR 3)) zero_le_one))
          _ = _ := by ring

end Matrix.SpecialLinearGroup
