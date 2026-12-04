/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Topology.MetricSpace.Holder

/-!
# The real cube root

The real cube root `TauCeti.cubeRoot y = sign(y) |y|^{1/3}` is the inverse of the cube map
`x ↦ x³` on `ℝ` (`TauCeti.pow_three_cubeRoot`, `TauCeti.cubeRoot_pow_three`,
`TauCeti.cubeRoot_eq_iff`). It is odd, strictly monotone, agrees with `y ^ (1/3)` for `y ≥ 0`, and
is `1/3`-Hölder with constant `2` (`TauCeti.holderWith_cubeRoot`). The Hölder bound comes from the
inequality `|u - v|³ ≤ 4 |u³ - v³|` (`TauCeti.abs_sub_pow_three_le`).
-/

public section

namespace TauCeti

/-- `(x ^ (1/3)) ^ 3 = x` for `x ≥ 0`. -/
private theorem rpow_one_div_three_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  simpa using Real.rpow_inv_natCast_pow hx three_ne_zero

/-- `(x ^ 3) ^ (1/3) = x` for `x ≥ 0`. -/
private theorem pow_three_rpow_one_div {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  simpa using Real.pow_rpow_inv_natCast hx three_ne_zero

/-- The real cube root, `y ↦ sign(y) |y|^{1/3}`. -/
noncomputable def cubeRoot (y : ℝ) : ℝ :=
  SignType.sign y * |y| ^ (1 / 3 : ℝ)

/-- The defining formula of `cubeRoot`. -/
theorem cubeRoot_def (y : ℝ) : cubeRoot y = SignType.sign y * |y| ^ (1 / 3 : ℝ) := by
  rw [cubeRoot]

/-- The cube of the cube root is the identity. -/
@[simp]
theorem pow_three_cubeRoot (y : ℝ) : cubeRoot y ^ 3 = y := by
  have h := rpow_one_div_three_pow (abs_nonneg y)
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [cubeRoot_def, sign_neg hy, mul_pow, h, abs_of_neg hy]
    norm_num
  · simp [cubeRoot_def]
  · rw [cubeRoot_def, sign_pos hy, mul_pow, h, abs_of_pos hy]
    norm_num

/-- The cube root of a cube is the original number. -/
@[simp]
theorem cubeRoot_pow_three (x : ℝ) : cubeRoot (x ^ 3) = x :=
  (Odd.strictMono_pow (R := ℝ) (by decide)).injective (pow_three_cubeRoot (x ^ 3))

/-- The cube root of `y` is the unique `x` with `x ^ 3 = y`. -/
theorem cubeRoot_eq_iff {x y : ℝ} : cubeRoot y = x ↔ x ^ 3 = y := by
  constructor
  · rintro rfl
    exact pow_three_cubeRoot y
  · rintro rfl
    exact cubeRoot_pow_three x

/-- The cube root is strictly monotone. -/
theorem strictMono_cubeRoot : StrictMono cubeRoot := fun a b h ↦
  (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).lt_iff_lt.1 (by simpa using h)

/-- The cube root of `0` is `0`. -/
@[simp]
theorem cubeRoot_zero : cubeRoot 0 = 0 := by
  simp [cubeRoot_def]

/-- The cube root is odd. -/
@[simp]
theorem cubeRoot_neg (y : ℝ) : cubeRoot (-y) = -cubeRoot y := by
  rw [← cubeRoot_pow_three (-cubeRoot y), Odd.neg_pow (by decide), pow_three_cubeRoot]

/-- On nonnegative inputs the cube root is the real power `y ^ (1/3)`. -/
theorem cubeRoot_of_nonneg {y : ℝ} (hy : 0 ≤ y) : cubeRoot y = y ^ (1 / 3 : ℝ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  · rw [cubeRoot_def, sign_pos hy, abs_of_pos hy, SignType.coe_one, one_mul]

open scoped NNReal in
/-- The cube root is `1/3`-Hölder with constant `2`: `|∛a - ∛b| ≤ 2 |a - b|^{1/3}`. -/
theorem holderWith_cubeRoot : HolderWith 2 (1 / 3) cubeRoot := by
  refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun a _ b _ ↦ ?_)
  rw [Real.dist_eq, Real.dist_eq]
  set u := cubeRoot a
  set v := cubeRoot b
  have hab : a - b = u ^ 3 - v ^ 3 := by rw [pow_three_cubeRoot, pow_three_cubeRoot]
  have hexp : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  rw [hexp, NNReal.coe_ofNat, hab]
  have hkey := abs_sub_pow_three_le u v
  -- Take cube roots of `|u - v|³ ≤ 4 |u³ - v³|`.
  have hroot : |u - v| ≤ 4 ^ (1 / 3 : ℝ) * |u ^ 3 - v ^ 3| ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (abs_nonneg _)]
    calc |u - v| = (|u - v| ^ 3) ^ (1 / 3 : ℝ) := (pow_three_rpow_one_div (abs_nonneg _)).symm
      _ ≤ (4 * |u ^ 3 - v ^ 3|) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hkey (by norm_num)
  have h4 : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
    rw [← pow_three_rpow_one_div (x := 2) zero_le_two]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  exact hroot.trans (mul_le_mul_of_nonneg_right h4 (by positivity))

/-- The cube root is continuous. -/
theorem continuous_cubeRoot : Continuous cubeRoot :=
  holderWith_cubeRoot.continuous (by norm_num)

end TauCeti
