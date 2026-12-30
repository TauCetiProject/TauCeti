/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Asymptotics.Defs
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Growth of complex exponentials with purely imaginary frequency

For real `s` with `|s| ≤ t`, the exponential `e^{i s z}` is bounded by `e^{t |Im z|}`. For
purely imaginary `s`, translating the argument of `e^{s z}` by a fixed complex number changes the
growth rate `e^{|Im s| |Im z|}` by at most a constant factor.

## Main results

* `TauCeti.norm_cexp_I_mul_le`: `‖e^{i s z}‖ ≤ e^{t |Im z|}` for `|s| ≤ t`.
* `Complex.isBigO_cexp_mul_sub`: `e^{s (z - a)} = O(e^{|Im s| |Im z|})` along any filter, for
  `Re s = 0`.
* `Complex.isBigO_cos_sub`, `Complex.isBigO_sin_sub`: `cos (z - a)` and `sin (z - a)` are
  `O(e^{|Im z|})` along any filter.
-/

public section

open Asymptotics Filter

namespace TauCeti

open Complex

/-- `|e^{isz}| ≤ e^{t |Im z|}` for `|s| ≤ t`. -/
theorem norm_cexp_I_mul_le {s t : ℝ} (hs : |s| ≤ t) (z : ℂ) :
    ‖cexp (I * s * z)‖ ≤ Real.exp (t * |z.im|) := by
  rw [norm_exp, Real.exp_le_exp]
  have : (I * s * z).re = -(s * z.im) := by simp [mul_comm]
  rw [this]
  calc -(s * z.im) ≤ |s * z.im| := neg_le_abs _
    _ = |s| * |z.im| := abs_mul _ _
    _ ≤ t * |z.im| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)

end TauCeti

namespace Complex

/-- For purely imaginary `s` and any `a`, `e^{s (z - a)} = O(e^{|Im s| |Im z|})` along any
filter, with the constant `e^{|Im s| |Im a|}`. -/
theorem isBigO_cexp_mul_sub {l : Filter ℂ} {s : ℂ} (hs : s.re = 0) (a : ℂ) :
    (fun z ↦ cexp (s * (z - a))) =O[l] fun z ↦ Real.exp (|s.im| * |z.im|) := by
  have hs' : s = I * s.im := by
    apply Complex.ext <;> simp [hs]
  refine IsBigO.of_bound (Real.exp (|s.im| * |a.im|)) (Eventually.of_forall fun z ↦ ?_)
  have h := TauCeti.norm_cexp_I_mul_le (s := s.im) le_rfl (z - a)
  rw [← hs'] at h
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
  refine h.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  rw [sub_im, add_comm |a.im|]
  exact abs_sub _ _

/-- `cos (z - a) = O(e^{|Im z|})` along any filter, with the constant `e^{|Im a|}`. -/
theorem isBigO_cos_sub {l : Filter ℂ} (a : ℂ) :
    (fun z ↦ cos (z - a)) =O[l] fun z ↦ Real.exp |z.im| := by
  refine IsBigO.of_bound (Real.exp |a.im|) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, add_comm]
  refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
  rw [sub_im]
  exact abs_sub _ _

/-- `sin (z - a) = O(e^{|Im z|})` along any filter, with the constant `e^{|Im a|}`. -/
theorem isBigO_sin_sub {l : Filter ℂ} (a : ℂ) :
    (fun z ↦ sin (z - a)) =O[l] fun z ↦ Real.exp |z.im| := by
  refine IsBigO.of_bound (Real.exp |a.im|) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, add_comm]
  refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
  rw [sub_im]
  exact abs_sub _ _

end Complex
