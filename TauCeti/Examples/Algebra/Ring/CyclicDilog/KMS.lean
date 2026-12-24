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

At order one both sides are `1`. At order two the root of unity is `-1`, and two points check the
exponents, shifts and sign in `IsPrimitiveRoot.kms`: the point `(1/2, 1/3, 3 √6 / 8)`, and the point
`(2, 2, -1)`, at which `x ^ n = y ^ n` and `z ^ n = 1`.
-/

namespace TauCeti.Examples

/-- At order one both sides are `1`. -/
example {K : Type*} [Field K] (ζ x y z : K) :
    cyclicHypergeom 1 ζ x y z ^ 1 * cyclicDilog 1 ζ x⁻¹ * cyclicDilog 1 ζ (ζ * y) *
        cyclicDilog 1 ζ (ζ / z) =
      (ζ * y) ^ (1 * (1 - 1) / 2) * cyclicDilog 1 ζ 1 * cyclicDilog 1 ζ (ζ * y / x) *
        cyclicDilog 1 ζ (x / (y * z)) := by
  simp

/-- At `(1/2, 1/3, 3 √6 / 8)` both sides are `-2/9 - 4 √6 / 27`. -/
example :
    cyclicHypergeom 2 (-1) (1 / 2 : ℝ) (1 / 3) (3 * √6 / 8) ^ 2 * cyclicDilog 2 (-1) (1 / 2 : ℝ)⁻¹ *
        cyclicDilog 2 (-1) (-1 * (1 / 3) : ℝ) * cyclicDilog 2 (-1) (-1 / (3 * √6 / 8)) =
      -2 / 9 - 4 * √6 / 27 := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h0 : √6 ≠ 0 := by positivity
  rw [(IsPrimitiveRoot.neg_one 0 (by norm_num)).kms (by norm_num) (by norm_num) (by norm_num)
    (by linear_combination 1 / 8 * h6)]
  simp only [cyclicDilog_eq_prod, Finset.prod_range_succ, Finset.prod_range_zero]
  field_simp
  linear_combination 216 * h6

/-- At `(2, 2, -1)`, where `x ^ 2 = y ^ 2`, both sides are `0`. -/
example :
    cyclicHypergeom 2 (-1) (2 : ℚ) 2 (-1) ^ 2 * cyclicDilog 2 (-1) (2 : ℚ)⁻¹ *
        cyclicDilog 2 (-1) (-1 * 2 : ℚ) * cyclicDilog 2 (-1) (-1 / -1 : ℚ) = 0 := by
  rw [(IsPrimitiveRoot.neg_one 0 (by norm_num)).kms (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [cyclicDilog_eq_prod, Finset.prod_range_succ]

end TauCeti.Examples
