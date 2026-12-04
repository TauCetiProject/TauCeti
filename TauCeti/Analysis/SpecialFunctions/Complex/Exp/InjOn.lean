/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Injectivity of the complex exponential on horizontal strips

The complex exponential has period `2π i`, so it is injective on every horizontal strip
`{x | x.im ∈ [a, b)}` of height `b - a ≤ 2π`. Mathlib's `Complex.exp_inj_of_neg_pi_lt_of_le_pi`
is the case of the strip `-π < im ≤ π`, and `Circle.exp_injOn_Ico` is the real version for
`t ↦ exp (t i)`.

## Main results

* `TauCeti.Complex.exp_injOn_im_mem_Ico`: `exp` is injective on `{x | x.im ∈ Set.Ico a b}` when
  `b - a ≤ 2π`.

The statement for the strip `-π ≤ im < π` is adapted from the Lean project `lean-NASC`
(https://github.com/bjbraams/lean-NASC), file `NASC/Support/Analysis.lean`
(`exp_injOn_im_mem_Ico`).
-/

public section

open Real

namespace TauCeti

namespace Complex

/-- The complex exponential is injective on the horizontal strip `{x | x.im ∈ [a, b)}` of height
`b - a ≤ 2π`. -/
theorem exp_injOn_im_mem_Ico {a b : ℝ} (h : b - a ≤ 2 * π) :
    Set.InjOn _root_.Complex.exp {x : ℂ | x.im ∈ Set.Ico a b} := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := _root_.Complex.exp_eq_exp_iff_exists_int.mp hxy
  have him : x.im = y.im + k * (2 * π) := by simpa using congrArg _root_.Complex.im hk
  -- The imaginary parts differ by less than `2π` in absolute value, so `k = 0`.
  have hk1 : (k : ℝ) < 1 := by
    have : (k : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hx.2, hy.1]
    exact lt_of_mul_lt_mul_right this two_pi_pos.le
  have hk2 : (-1 : ℝ) < k := by
    have : -1 * (2 * π) < (k : ℝ) * (2 * π) := by linarith [hx.1, hy.2]
    exact lt_of_mul_lt_mul_right this two_pi_pos.le
  obtain rfl : k = 0 := by
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    omega
  simpa using hk

end Complex

end TauCeti
