/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Nonnegative real powers with nonnegative rational exponents

Writing a nonnegative rational `q` as the reduced fraction `q.num / q.den`, the real power
`x ^ (1 / q)` of `x : ℝ≥0` is `(x ^ q.den) ^ (1 / q.num)`. For `q ≠ 0`, so that `q.num > 0`, this
turns an inequality against `x ^ (1 / q)` into one between natural-number powers, via
`NNReal.rpow_inv_le_iff` and `NNReal.le_rpow_inv_iff`.

## Main results

* `NNReal.rpow_inv_nnratCast`: `x ^ (1 / q) = (x ^ q.den) ^ (1 / q.num)`.
* `NNReal.rpow_inv_nnratCast_pow_num`: for `q ≠ 0`, `(x ^ (1 / q)) ^ q.num = x ^ q.den`.
* `NNReal.rpow_inv_mem_Ioo`: for `0 < x < 1` and real `r > 0`, `x ^ (1 / r)` lies in `(0, 1)`.
* `NNReal.rpow_inv_nnratCast_mem_Ioo`, `NNReal.rpow_inv_nnratCast_le_rpow_inv_nnratCast`: for
  `0 < x < 1`, `x ^ (1 / q)` lies in `(0, 1)` and is monotone in `q ≠ 0`.
* `Real.pow_den_mul_rpow_nnratCast`: for real `x ≥ 0`, `(x ^ (q.den * n)) ^ q = x ^ (q.num * n)`.
-/

public section

open scoped NNReal

/-- Writing `q = a / b` in lowest terms, `(x ^ (b * n)) ^ q = x ^ (a * n)` for real `x ≥ 0`. -/
theorem Real.pow_den_mul_rpow_nnratCast {x : ℝ} (hx : 0 ≤ x) (q : ℚ≥0) (n : ℕ) :
    (x ^ (q.den * n)) ^ (q : ℝ) = x ^ (q.num * n) := by
  have hq : (q : ℝ) * q.den = q.num := by exact_mod_cast NNRat.mul_den_eq_num q
  rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul hx]
  congr 1
  push_cast
  linear_combination (n : ℝ) * hq

namespace NNReal

/-- Writing `q = a / b` in lowest terms, `x ^ (1 / q) = (x ^ b) ^ (1 / a)`. -/
theorem rpow_inv_nnratCast (x : ℝ≥0) (q : ℚ≥0) :
    x ^ ((q : ℝ)⁻¹) = (x ^ q.den) ^ ((q.num : ℝ)⁻¹) := by
  rw [NNRat.cast_def, inv_div, div_eq_mul_inv, rpow_mul, rpow_natCast]

/-- Writing `q = a / b ≠ 0` in lowest terms, `ρ = x ^ (1 / q)` solves `ρ ^ a = x ^ b`. -/
theorem rpow_inv_nnratCast_pow_num (x : ℝ≥0) {q : ℚ≥0} (hq : q ≠ 0) :
    (x ^ ((q : ℝ)⁻¹)) ^ q.num = x ^ q.den := by
  rw [rpow_inv_nnratCast, rpow_inv_natCast_pow _ (NNRat.num_ne_zero.mpr hq)]

/-- For `0 < x < 1` and real `r > 0`, the power `x ^ (1 / r)` lies in `(0, 1)`. -/
theorem rpow_inv_mem_Ioo {x : ℝ≥0} (hx : x ∈ Set.Ioo 0 1) {r : ℝ} (hr : 0 < r) :
    x ^ r⁻¹ ∈ Set.Ioo 0 1 :=
  ⟨rpow_pos hx.1, rpow_lt_one hx.2 (inv_pos.mpr hr)⟩

/-- For `0 < x < 1` and `q ≠ 0`, the power `x ^ (1 / q)` lies in `(0, 1)`. -/
theorem rpow_inv_nnratCast_mem_Ioo {x : ℝ≥0} (hx : x ∈ Set.Ioo 0 1) {q : ℚ≥0} (hq : q ≠ 0) :
    x ^ ((q : ℝ)⁻¹) ∈ Set.Ioo 0 1 :=
  rpow_inv_mem_Ioo hx (by positivity)

/-- For `x ≤ 1`, the power `x ^ (1 / q)` is monotone in `q ≠ 0`. -/
theorem rpow_inv_nnratCast_le_rpow_inv_nnratCast {x : ℝ≥0} (hx : x ≤ 1) {q q' : ℚ≥0}
    (hq : q ≠ 0) (hqq' : q ≤ q') : x ^ ((q : ℝ)⁻¹) ≤ x ^ ((q' : ℝ)⁻¹) := by
  rw [← coe_le_coe, coe_rpow, coe_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge' x.val_nonneg hx (by positivity)
    (inv_anti₀ (by positivity) (by exact_mod_cast hqq'))

end NNReal
