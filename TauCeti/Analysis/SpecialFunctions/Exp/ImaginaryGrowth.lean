/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Growth of complex exponentials with purely imaginary frequency

For purely imaginary `s` with `|Im s| ≤ 1`, translating the argument of `exp (s * z)` by
a fixed complex number changes the bound `exp |Im z|` by at most a constant factor.
-/

public section

open Asymptotics Filter

namespace Complex

/-- For purely imaginary `s` with `|Im s| ≤ 1`, the envelope `|e^{s (z - a)}| |z|^p` of an
oscillatory expansion is `O(e^{|Im z|} |z|^p)`, along any filter. -/
theorem isBigO_norm_cexp_mul_rpow {l : Filter ℂ} {s : ℂ} (a : ℂ) (hs : s.re = 0)
    (hs1 : |s.im| ≤ 1) (p : ℝ) :
    (fun z ↦ ‖cexp (s * (z - a))‖ * ‖z‖ ^ p) =O[l] fun z ↦ Real.exp |z.im| * ‖z‖ ^ p := by
  refine IsBigO.of_bound (Real.exp |s.im * a.im|) (Eventually.of_forall fun z ↦ ?_)
  have hre : (s * (z - a)).re = -(s.im * z.im) + s.im * a.im := by
    simp only [mul_re, hs, sub_re, sub_im, zero_mul, zero_sub]
    ring
  have h₁ : -(s.im * z.im) ≤ |z.im| := (neg_le_abs _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs1)
  have hp : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  rw [norm_mul, norm_mul, norm_norm, norm_exp, hre, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg hp, ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [le_abs_self (s.im * a.im)]))
    hp

end Complex
