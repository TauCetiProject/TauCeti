/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Injectivity of the complex exponential on horizontal strips

The complex exponential has period `2π i`, so it is injective on every horizontal strip
`{x | x.im ∈ [a, b)}` of height `b - a ≤ 2π`. Mathlib's `Complex.exp_inj_of_neg_pi_lt_of_le_pi`
is the case of the strip `-π < im ≤ π`, and `Circle.exp_injOn_Ico` is the real version for
`t ↦ exp (t i)`. The strip version follows from `Complex.eq_of_exp_eq_of_abs_im_sub_lt`.

After the change of variables `x = 2πi r`, the strip `[0, 2π)` says that a nonzero complex number
is `exp(2πi r)` for exactly one `r` with real part in `[0, 1)`. Since `‖exp(2πi r)‖ = 1` exactly
when `r` is real, a complex number of norm one is `exp(2πi t)` for exactly one real `t ∈ [0, 1)`.

## Main results

* `Complex.exp_injOn_im_mem_Ico`: `exp` is injective on `{x | x.im ∈ Set.Ico a b}` when
  `b - a ≤ 2π`.
* `Complex.existsUnique_re_mem_Ico_exp_two_pi_I_mul_eq`: for `z ≠ 0`, the equation
  `exp(2πi r) = z` has exactly one solution `r` with `r.re ∈ Set.Ico 0 1`.
* `Complex.existsUnique_mem_Ico_exp_two_pi_I_mul_ofReal_eq`: for `‖z‖ = 1`, the equation
  `exp(2πi t) = z` has exactly one real solution `t ∈ Set.Ico 0 1`.

The statement for the strip `-π ≤ im < π` is adapted from the Lean project `lean-NASC`
(https://github.com/bjbraams/lean-NASC), file `NASC/Support/Analysis.lean`
(`exp_injOn_im_mem_Ico`).
-/

public section

open Real

namespace Complex

/-- The complex exponential is injective on the horizontal strip `{x | x.im ∈ [a, b)}` of height
`b - a ≤ 2π`. -/
theorem exp_injOn_im_mem_Ico {a b : ℝ} (h : b - a ≤ 2 * π) :
    Set.InjOn exp {x : ℂ | x.im ∈ Set.Ico a b} := fun x hx y hy hxy ↦
  -- The imaginary parts differ by less than `b - a ≤ 2π`.
  eq_of_exp_eq_of_abs_im_sub_lt hxy (by
    rw [sub_im, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

/-- A nonzero complex number `z` is `exp(2πi r)` for a unique complex `r` with real part
in `[0, 1)`. -/
theorem existsUnique_re_mem_Ico_exp_two_pi_I_mul_eq {z : ℂ} (hz : z ≠ 0) :
    ∃! r : ℂ, r.re ∈ Set.Ico 0 1 ∧ exp (2 * π * I * r) = z := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  -- `r ↦ 2πi r` maps the strip `re ∈ [0, 1)` into the strip `im ∈ [0, 2π)`.
  have him {r : ℂ} (hr : r.re ∈ Set.Ico 0 1) :
      2 * π * I * r ∈ {x : ℂ | x.im ∈ Set.Ico 0 (2 * π)} := by
    have h : (2 * π * I * r).im = 2 * π * r.re := by simp
    rw [Set.mem_ofPred_eq, h]
    exact ⟨mul_nonneg two_pi_pos.le hr.1, mul_lt_of_lt_one_right two_pi_pos hr.2⟩
  refine existsUnique_of_exists_of_unique ?_ fun r s hr hs ↦ mul_left_cancel₀ hπ <|
    exp_injOn_im_mem_Ico (sub_zero _).le (him hr.1) (him hs.1) (hr.2.trans hs.2.symm)
  -- Subtract from the exponent `r₀` given by the logarithm the integer part of its real part.
  set r₀ := log z / (2 * π * I)
  refine ⟨r₀ - ⌊r₀.re⌋, ?_, ?_⟩
  · rw [sub_re, intCast_re]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · rw [mul_sub, Complex.exp_sub, mul_div_cancel₀ _ hπ, exp_log hz, mul_comm _ (⌊r₀.re⌋ : ℂ),
      exp_int_mul_two_pi_mul_I, div_one]

/-- A complex number `z` of norm one is `exp(2πi t)` for a unique real `t ∈ [0, 1)`: the exponent
of `Complex.existsUnique_re_mem_Ico_exp_two_pi_I_mul_eq` is real when `‖z‖ = 1`. -/
theorem existsUnique_mem_Ico_exp_two_pi_I_mul_ofReal_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃! t : ℝ, t ∈ Set.Ico 0 1 ∧ exp (2 * π * I * t) = z := by
  obtain ⟨r, ⟨hr, hrz⟩, huniq⟩ :=
    existsUnique_re_mem_Ico_exp_two_pi_I_mul_eq (norm_ne_zero_iff.1 (hz ▸ one_ne_zero))
  have hre : ((r.re : ℝ) : ℂ) = r :=
    Complex.ext (ofReal_re _)
      ((ofReal_im _).trans (norm_exp_two_pi_mul_I_mul_eq_one_iff.1 (hrz ▸ hz)).symm)
  refine ⟨r.re, ⟨hr, hre ▸ hrz⟩, fun t ht ↦ ?_⟩
  rw [← huniq t ⟨by simpa using ht.1, ht.2⟩, ofReal_re]

end Complex
