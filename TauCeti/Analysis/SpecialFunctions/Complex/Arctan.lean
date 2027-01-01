/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The complex arctangent on the real axis and in the right half-plane

Mathlib defines the complex arctangent through the Cayley transform `(1 + i z) / (1 - i z)`, as
`arctan z = -i / 2 * log ((1 + i z) / (1 - i z))`, and shows it agrees with the real arctangent on
real numbers (`Complex.ofReal_arctan`). Exponentiating gives the Cayley transform of a real number
`x` as a point of the unit circle, `(1 + i x) / (1 - i x) = e^{2 i arctan x}`. In the open right
half-plane the logarithm of the Cayley transform splits into those of `z + i` and `z - i`.

## Main results

* `Complex.one_add_mul_I_div_one_sub_mul_I_eq_exp`: `(1 + i x) / (1 - i x) = e^{2 i arctan x}` for
  real `x`.
* `Complex.one_add_mul_I_eq_sqrt_mul_exp`: the polar form `1 + i x = √(1 + x²) e^{i arctan x}` for
  real `x`.
* `Complex.one_add_tan_mul_I_cpow_neg` evaluates `(1 + i tan t)^{−s}` for `|t| < π/2`.
* `Complex.arctan_eq_log_add_I_sub_log_sub_I`:
  `arctan z = π / 2 + i / 2 * (log (z + i) - log (z - i))` for `0 < z.re`.
-/

public section

open scoped Real

namespace Complex

/-- **The Cayley transform of a real number** is a point of the unit circle:
`(1 + i x) / (1 - i x) = e^{2 i arctan x}`. This is the defining formula of the complex arctangent
`Complex.arctan`, which agrees with the real one on real numbers. -/
theorem one_add_mul_I_div_one_sub_mul_I_eq_exp (x : ℝ) :
    (1 + x * I) / (1 - x * I) = exp (↑(2 * Real.arctan x) * I) := by
  have hne (s : ℝ) : 1 + s * x * I ≠ 0 := fun h => by simpa using congrArg re h
  have h₁ : 1 + (x : ℂ) * I ≠ 0 := by simpa using hne 1
  have h₂ : 1 - (x : ℂ) * I ≠ 0 := by simpa [sub_eq_add_neg] using hne (-1)
  -- Unfolding `arctan`, the exponent is `2 * (-i / 2 * log w) * i = -i² log w = log w`.
  have harg : (↑(2 * Real.arctan x) * I : ℂ) = log ((1 + x * I) / (1 - x * I)) := by
    rw [ofReal_mul, ofReal_arctan, arctan]
    push_cast
    linear_combination -log ((1 + x * I) / (1 - x * I)) * I_sq
  rw [harg, exp_log (div_ne_zero h₁ h₂)]

/-- **The polar form of `1 + i x`** for real `x`: its modulus is `√(1 + x²)` and its argument is
`arctan x`. -/
theorem one_add_mul_I_eq_sqrt_mul_exp (x : ℝ) :
    1 + x * I = (√(1 + x ^ 2) : ℝ) * exp (Real.arctan x * I) := by
  have h : (√(1 + x ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  push_cast
  field_simp

/-- `1 + i tan t` has modulus `1 / cos t` and argument `t`, so that
`(1 + i tan t)^{−s} = (cos t)^s e^{−ist}` for `|t| < π/2`. -/
theorem one_add_tan_mul_I_cpow_neg {t : ℝ} (ht : t ∈ Set.Ioo (-(π / 2)) (π / 2)) (s : ℂ) :
    (1 + Real.tan t * I) ^ (-s) = (Real.cos t : ℂ) ^ s * exp (-(I * s * t)) := by
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
  rw [one_add_mul_I_eq_sqrt_mul_exp, Real.arctan_tan ht.1 ht.2,
    inv_eq_iff_eq_inv.mp (Real.inv_sqrt_one_add_tan_sq hc), ofReal_mul_cpow (inv_nonneg.2 hc.le),
    TauCeti.exp_cpow (z := t * I)
      (by simpa using (by linarith [ht.1, Real.pi_pos] : -π < t))
      (by simpa using (by linarith [ht.2, Real.pi_pos] : t ≤ π)),
    ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hc.le]; exact Real.pi_ne_zero.symm),
    cpow_neg, inv_inv]
  congr 2
  ring

/-- In the open right half-plane, `arctan z = π / 2 + i / 2 * (log (z + i) - log (z - i))` with
principal logarithms. -/
theorem arctan_eq_log_add_I_sub_log_sub_I {z : ℂ} (hz : 0 < z.re) :
    arctan z = π / 2 + I / 2 * (log (z + I) - log (z - I)) := by
  have hp : 0 < (z + I).re := by simpa using hz
  have hm : 0 < (z - I).re := by simpa using hz
  have hp₀ := ne_zero_of_re_pos hp
  have h₁ : 1 - z * I ≠ 0 := by
    rw [show 1 - z * I = -I * (z + I) by linear_combination I_sq]
    exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) hp₀
  -- The Cayley transform `q` lies in the upper half-plane and `-q = (z - i) / (z + i)`.
  have hq : -((1 + z * I) / (1 - z * I)) = (z - I) / (z + I) := by
    rw [← neg_div, div_eq_div_iff h₁ hp₀]
    linear_combination -2 * z * I_sq
  have him : 0 < ((1 + z * I) / (1 - z * I)).im := by
    have hn := normSq_pos.2 h₁
    rw [div_im, ← sub_div]
    refine div_pos ?_ hn
    simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, mul_re, mul_im, I_re, I_im]
    linarith
  have h := log_neg_eq_log_sub_pi_mul_I_iff.2 (.inl him)
  rw [hq, log_div_of_re_pos hm hp] at h
  rw [arctan]
  linear_combination (I / 2) * h - (π : ℂ) / 2 * I_sq

end Complex
