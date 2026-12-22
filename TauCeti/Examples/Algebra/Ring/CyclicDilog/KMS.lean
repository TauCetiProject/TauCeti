/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.CyclicDilog.KMS
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Kashaev–Mangazeev–Stroganov identity at orders one and two

At order two the root of unity is `-1`, and the identity with denominators cleared is a multiple
of the relation `(1 - y ^ 2) z ^ 2 = 1 - x ^ 2`. This gives the identity itself over every
field, and checks the exponents and shifts in `TauCeti.kms_iff_cleared`. The value at
`(x, y, z) = (1/2, 1/3, 3 √6 / 8)` is a numerical check of the sign.
-/

public section

namespace TauCeti.Examples

/-- At order one both sides are `1`. -/
example {K : Type*} [Field K] (ζ x y z : K) :
    cyclicHypergeom 1 ζ x y z ^ 1 * cyclicDilog 1 ζ x⁻¹ * cyclicDilog 1 ζ (ζ * y) *
        cyclicDilog 1 ζ (ζ / z) =
      (ζ * y) ^ (1 * (1 - 1) / 2) * cyclicDilog 1 ζ 1 * cyclicDilog 1 ζ (ζ * y / x) *
        cyclicDilog 1 ζ (x / (y * z)) := by
  simp

/-- The cleared identity at order two holds in every commutative ring. -/
theorem kms_two_cleared {R : Type*} [CommRing R] {x y z : R}
    (h : (1 - y ^ 2) * z ^ 2 = 1 - x ^ 2) :
    cyclicHypergeomNumerator 2 (-1) x y z ^ 2 * cyclicDilogHomogenized 2 (-1) x 1 *
        cyclicDilog 2 (-1) (-1 * y) * cyclicDilogHomogenized 2 (-1) z (-1) =
      (-1) ^ (2 * (2 - 1) / 2) * (1 - x ^ 2) ^ 2 * cyclicDilog 2 (-1) 1 *
        cyclicDilogHomogenized 2 (-1) x (-1 * y) * cyclicDilogHomogenized 2 (-1) (y * z) x := by
  simp only [cyclicHypergeomNumerator_def, qPochhammer_def, cyclicDilog_eq_prod,
    cyclicDilogHomogenized_eq_prod, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.sum_range_zero, Finset.prod_range_zero, Nat.sub_zero, Nat.add_one_sub_one,
    Nat.reduceMul, Nat.reduceDiv]
  linear_combination (1 - x) ^ 2 * (1 + x) * ((1 + y) * z + 2 * x + 1 - y) * h

/-- The identity at order two, over every field. -/
theorem kms_two {K : Type*} [Field K] {x y z : K} (hx : x ≠ 0)
    (hy : y ≠ 0) (hz : z ≠ 0) (hx2 : x ^ 2 ≠ 1) (h : (1 - y ^ 2) * z ^ 2 = 1 - x ^ 2) :
    cyclicHypergeom 2 (-1) x y z ^ 2 * cyclicDilog 2 (-1) x⁻¹ * cyclicDilog 2 (-1) (-1 * y) *
        cyclicDilog 2 (-1) (-1 / z) =
      (-1 * y) ^ (2 * (2 - 1) / 2) * cyclicDilog 2 (-1) 1 * cyclicDilog 2 (-1) (-1 * y / x) *
        cyclicDilog 2 (-1) (x / (y * z)) := by
  exact (kms_iff_cleared (by norm_num) hx hy hz hx2).mpr (kms_two_cleared h)

/-- At `(1/2, 1/3, 3 √6 / 8)` both sides are `-2/9 - 4 √6 / 27`. -/
example :
    cyclicHypergeom 2 (-1) (1 / 2 : ℝ) (1 / 3) (3 * √6 / 8) ^ 2 * cyclicDilog 2 (-1) (1 / 2 : ℝ)⁻¹ *
        cyclicDilog 2 (-1) (-1 * (1 / 3) : ℝ) * cyclicDilog 2 (-1) (-1 / (3 * √6 / 8)) =
      -2 / 9 - 4 * √6 / 27 := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h0 : √6 ≠ 0 := by positivity
  rw [kms_two (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (by linear_combination 1 / 8 * h6)]
  simp only [cyclicDilog_eq_prod, Finset.prod_range_succ, Finset.prod_range_zero]
  field_simp
  linear_combination 216 * h6

end TauCeti.Examples
