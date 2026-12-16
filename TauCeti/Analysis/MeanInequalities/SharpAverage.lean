/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Basic.Real.ConjExponents

/-!
# A sharp asymmetric bound for powers of arithmetic means

For `r > 1` and nonnegative `a`, `c`, weighted convexity gives
`((a + c) / 2) ^ r ≤ a ^ r + (2 ^ (r / (r - 1)) - 1) ^ (1 - r) * c ^ r`.
The coefficient of `c ^ r` is attained at `a = c / (2 ^ (r / (r - 1)) - 1)`.
We record the power identities and the equality calculation alongside the bound.
-/

public section

namespace TauCeti

/-- Raising a base greater than one to the conjugate exponent of `r > 1`
strictly increases it. -/
theorem self_lt_rpow_div_sub_one {x r : ℝ} (hx : 1 < x) (hr : 1 < r) :
    x < x ^ (r / (r - 1)) := by
  exact Real.self_lt_rpow_of_one_lt hx (Real.HolderConjugate.conjExponent hr).symm.lt

/-- The conjugate-power identity for a positive base, written as a product of powers.
The identity holds for every real exponent other than one. -/
theorem rpow_div_sub_one_rpow {x r : ℝ} (hx : 0 < x) (hr : r ≠ 1) :
    (x ^ (r / (r - 1))) ^ r = x ^ r * x ^ (r / (r - 1)) := by
  rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  congr 1
  rw [← sub_eq_iff_eq_add, ← mul_sub_one, div_mul_cancel₀ _ (sub_ne_zero.mpr hr)]

/-- A sharp asymmetric bound on the real power of an arithmetic mean.
The coefficient of `a ^ r` is one; equality holds when
`a = c / (2 ^ (r / (r - 1)) - 1)`. -/
theorem add_div_two_rpow_le {r : ℝ} (hr : 1 < r) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ((a + c) / 2) ^ r ≤ a ^ r + (2 ^ (r / (r - 1)) - 1) ^ (1 - r) * c ^ r := by
  let A : ℝ := 2 ^ (r / (r - 1))
  have hA : 1 < A := by linarith [self_lt_rpow_div_sub_one (by norm_num : (1 : ℝ) < 2) hr]
  have hk : 0 < A - 1 := sub_pos.mpr hA
  have hpow : A ^ r = 2 ^ r * A := rpow_div_sub_one_rpow (by norm_num) hr.ne'
  have h := (convexOn_rpow hr.le).2
    (by positivity : 0 ≤ A * a / 2) (by positivity : 0 ≤ A * c / (2 * (A - 1)))
    (by positivity : 0 ≤ 1 / A) (by positivity : 0 ≤ (A - 1) / A)
    (by field_simp; ring : 1 / A + (A - 1) / A = 1)
  simp only [smul_eq_mul] at h
  have havg : 1 / A * (A * a / 2) + (A - 1) / A * (A * c / (2 * (A - 1))) =
      (a + c) / 2 := by field_simp
  rw [havg] at h
  have hexp : (A - 1) ^ (1 - r) = (A - 1) / (A - 1) ^ r := by
    rw [Real.rpow_sub hk, Real.rpow_one]
  rw [hexp]
  convert h using 1
  rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow (by positivity) ha,
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hc,
    Real.mul_rpow (by norm_num) hk.le, hpow]
  field_simp

/-- The difference between the power of `(t + 1) / 2` and the power of `t`,
for `t = (2 ^ (r / (r - 1)) - 1)⁻¹`, is the sharp coefficient in
`add_div_two_rpow_le`. -/
theorem add_one_div_two_rpow_sub_rpow_inv_sub_one {r : ℝ} (hr : 1 < r) :
    (((2 ^ (r / (r - 1)) - 1)⁻¹ + 1) / 2) ^ r -
      ((2 ^ (r / (r - 1)) - 1)⁻¹ : ℝ) ^ r =
        (2 ^ (r / (r - 1)) - 1) ^ (1 - r) := by
  let A : ℝ := 2 ^ (r / (r - 1))
  have hA : 1 < A := by linarith [self_lt_rpow_div_sub_one (by norm_num : (1 : ℝ) < 2) hr]
  have hk : 0 < A - 1 := sub_pos.mpr hA
  have havg : ((A - 1)⁻¹ + 1) / 2 = A / (2 * (A - 1)) := by field_simp; ring
  rw [havg, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) hk.le, Real.inv_rpow hk.le,
    Real.rpow_sub hk, Real.rpow_one, rpow_div_sub_one_rpow (by norm_num) hr.ne']
  field_simp
  ring

end TauCeti
