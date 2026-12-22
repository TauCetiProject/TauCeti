/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Growth of complex exponentials with purely imaginary frequency

For purely imaginary `s` with `|Im s| ≤ 1`, translating the argument of `exp (s * z)` by
a fixed complex number changes the bound `exp |Im z|` by at most a constant factor.

## Main results

* `Complex.norm_cexp_mul_sub_le`: `‖e^{s (z - a)}‖ ≤ e^{|Im (s a)|} e^{|Im z|}`.
* `Complex.isBigO_cexp_mul_sub`: `e^{s (z - a)} = O(e^{|Im z|})` along any filter.
-/

public section

open Asymptotics Filter

namespace Complex

/-- For purely imaginary `s` with `|Im s| ≤ 1` and any `a`, the exponential `e^{s (z - a)}` is
bounded by `e^{|Im (s a)|} e^{|Im z|}`. -/
theorem norm_cexp_mul_sub_le {s : ℂ} (hs : s.re = 0) (hs1 : |s.im| ≤ 1) (a z : ℂ) :
    ‖cexp (s * (z - a))‖ ≤ Real.exp |s.im * a.im| * Real.exp |z.im| := by
  have hre : (s * (z - a)).re = -(s.im * z.im) + s.im * a.im := by
    simp only [mul_re, hs, sub_re, sub_im, zero_mul, zero_sub]
    ring
  have h₁ : -(s.im * z.im) ≤ |z.im| := (neg_le_abs _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs1)
  rw [norm_exp, hre, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [le_abs_self (s.im * a.im)])

/-- For purely imaginary `s` with `|Im s| ≤ 1` and any `a`, `e^{s (z - a)} = O(e^{|Im z|})` along
any filter. -/
theorem isBigO_cexp_mul_sub {l : Filter ℂ} {s : ℂ} (hs : s.re = 0) (hs1 : |s.im| ≤ 1) (a : ℂ) :
    (fun z ↦ cexp (s * (z - a))) =O[l] fun z ↦ Real.exp |z.im| :=
  IsBigO.of_bound (Real.exp |s.im * a.im|) (Eventually.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact norm_cexp_mul_sub_le hs hs1 a z)

end Complex
