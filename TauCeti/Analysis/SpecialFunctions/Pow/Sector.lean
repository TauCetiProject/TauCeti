/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Principal complex powers on a sector

This file records pointwise facts about symmetric angular sectors and principal complex powers.
A closed symmetric sector can be described by a continuous inequality, and the principal
`β`-th root maps the open sector of opening `βπ` to the right half-plane. Recovering a point
from its principal root is `TauCeti.cpow_inv_cpow_of_arg_mem_Ioc`.

## Main results

* `TauCeti.arg_mem_Icc_iff_norm_mul_cos_le_re` characterizes a closed symmetric sector without
  referring to the discontinuous argument function on the target side.
* `TauCeti.cpow_inv_re_pos_of_arg_mem_sector` maps an open sector into the right half-plane.
* `TauCeti.arg_mem_Icc_of_arg_mem_sector` passes the closed-sector condition on the open upper
  part of a set to its closed upper part by continuity.
* `TauCeti.im_I_mul_cpow_inv_eq_zero` sends the boundary rays of a sector to the real axis under
  the power coordinate `I * w ^ (1 / β)`.
* `TauCeti.cos_mul_norm_rpow_le_re_exp_mul_cpow` is the cone inequality
  `cos δ ‖z‖ ^ y ≤ Re (exp (-φ i) z ^ y)` when the phase `arg z * y` lies within `δ ≤ π` of `φ`;
  `TauCeti.cos_mul_norm_le_re_exp_mul_cpow`, `TauCeti.cos_mul_norm_le_re_cpow` and
  `TauCeti.cos_mul_norm_rpow_le_re_cpow` are its special cases.
* `TauCeti.cos_mul_norm_le_re_exp_mul_cpow` bounds `z ^ β` on the closed upper half-plane below
  by a cone inequality, for `0 ≤ β ≤ 2`.
* `TauCeti.cos_mul_norm_le_re_cpow` is the same cone inequality on the closed right half-plane.
* `TauCeti.cos_mul_pi_div_two_pos`: the cone constant `cos (β π / 2)` is positive for
  `0 ≤ β < 1`.
* `TauCeti.cos_mul_norm_rpow_le_re_cpow` bounds the real part of `z ^ y` below by
  `cos (y π) ‖z‖ ^ y` on the whole plane, for `|y| ≤ 1`.
* `TauCeti.div_cpow_of_arg_sub_arg_mem` splits a principal power across `x / y` when
  `arg x - arg y` lies in the principal range.
* `TauCeti.div_cpow_of_re_nonneg_of_re_pos`: `(x / y) ^ w = x ^ w / y ^ w` for `x` in the closed
  and `y` in the open right half-plane.
* `TauCeti.mul_exp_mul_I_cpow_of_arg_eq`: `(z e^{iφ})^s = e^{iφs} z^s` when the principal phase
  of `z e^{iφ}` is `arg z + φ`.
* `TauCeti.neg_cpow_of_arg_nonpos`, `TauCeti.neg_cpow_of_arg_pos`: `(-z)^s = e^{±iπs} z^s`, with
  the upper sign for `arg z ≤ 0` and the lower sign for `0 < arg z`.
* `TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I`: the principal phase of
  `z e^{mπi}` is `arg z + mπ` only for `m = 0`, for `m = 1` with `z ≠ 0` and `arg z ≤ 0`, and for
  `m = -1` with `0 < arg z`; in the last two cases `z e^{mπi} = -z`.
* `Complex.neg_cpow_of_im_ne_zero`, `Complex.exp_sign_im_mul_cpow_neg`: off the real axis
  `(-z)^s = e^{-σsπi} z^s` and `e^{σsπi} z^{-s} = (-z)^{-s}`, with `σ` the sign of `Im z`.
* `Complex.I_mul_cpow`, `Complex.neg_I_mul_cpow`: `(± i z)^s = e^{± iπs/2} z^s`, with the upper
  sign for `arg z ≤ π / 2` and the lower sign for `-(π / 2) < arg z`.
* `Complex.norm_one_add_cpow_le_of_abs_arg_le`: on the sector `|arg u| ≤ π - δ` the power
  `(1 + u) ^ c` grows at most like `(1 + ‖u‖) ^ max 0 c.re`.
* `Complex.tendsto_cpow_cobounded_sector`: for `r > 0`, `z ↦ z ^ r` carries infinity in the
  closed sector `|arg z| ≤ θ` to infinity in the closed sector `|arg w| ≤ r θ`.
-/

public section

open Complex Set

namespace TauCeti

/-- A complex number lies in the closed sector of half-opening `a ≤ π` around the positive real
axis exactly when `‖z‖ * cos a ≤ z.re`. The right-hand side is continuous in `z`, so this
characterization passes to limits, unlike the argument itself. For `a = π / 2` this specializes
to `Complex.abs_arg_le_pi_div_two_iff`. -/
theorem arg_mem_Icc_iff_norm_mul_cos_le_re {z : ℂ} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi) :
    z.arg ∈ Icc (-a) a ↔ ‖z‖ * Real.cos a ≤ z.re := by
  rw [mem_Icc, ← abs_le]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [ha.1]
  rw [← norm_mul_cos_arg z, ← Real.cos_abs z.arg, mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz),
    Real.strictAntiOn_cos.le_iff_ge ha ⟨abs_nonneg _, abs_arg_le_pi z⟩]

/-- The principal inverse power maps the sector of opening `βπ` into the open right
half-plane. -/
theorem cpow_inv_re_pos_of_arg_mem_sector {z : ℂ} {β : ℝ} (hz : z ≠ 0)
    (harg : z.arg ∈ Ioo (-(Real.pi * β / 2)) (Real.pi * β / 2)) :
    0 < (z ^ ((β⁻¹ : ℝ) : ℂ)).re := by
  -- a nonempty sector has positive opening
  have hβ : 0 < β := by
    by_contra hb
    nlinarith [harg.1.trans harg.2, mul_nonneg Real.pi_pos.le (neg_nonneg.2 (not_lt.1 hb))]
  rw [cpow_ofReal_re, ← div_eq_mul_inv]
  refine mul_pos (by positivity) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · rw [lt_div_iff₀ hβ]
    linarith [harg.1]
  · rw [div_lt_iff₀ hβ]
    linarith [harg.2]

/-- A sector of opening `β * π` with `β < 2` has half-opening less than `π`. -/
theorem pi_mul_div_two_lt_pi {β : ℝ} (hβ : β < 2) :
    β * Real.pi / 2 < Real.pi := by
  nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hβ)]

/-- The closed upper part stays in the closed sector of half-opening `a`: the closed-sector
argument condition on the open upper part passes to its closure by continuity of `f`. -/
theorem arg_mem_Icc_of_arg_mem_sector {Ω : Set ℂ} {f : ℂ → ℂ} {a : ℝ}
    (hΩopen : IsOpen Ω) (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (hfcont : ContinuousOn f (Ω ∩ {z : ℂ | 0 ≤ z.im}))
    (hsector_open : ∀ z ∈ Ω ∩ {z : ℂ | 0 < z.im}, (f z).arg ∈ Icc (-a) a)
    {z : ℂ} (hz : z ∈ Ω ∩ {z : ℂ | 0 ≤ z.im}) :
    (f z).arg ∈ Icc (-a) a := by
  have hzclosure : z ∈ closure (Ω ∩ {y : ℂ | 0 < y.im}) := by
    apply hΩopen.inter_closure
    exact ⟨hz.1, by simpa only [Complex.closure_setOfPred_lt_im, mem_ofPred_eq] using hz.2⟩
  have hqcont : ContinuousWithinAt f (Ω ∩ {y : ℂ | 0 < y.im}) z :=
    (hfcont z hz).mono fun y hy => ⟨hy.1, by simpa only [mem_ofPred_eq] using hy.2.le⟩
  have htarget : IsClosed {q : ℂ | ‖q‖ * Real.cos a ≤ q.re} :=
    isClosed_le (continuous_norm.mul continuous_const) Complex.continuous_re
  apply (arg_mem_Icc_iff_norm_mul_cos_le_re ha).2
  have hmem : f z ∈ closure {q : ℂ | ‖q‖ * Real.cos a ≤ q.re} := by
    apply hqcont.mem_closure hzclosure
    intro y hy
    exact (arg_mem_Icc_iff_norm_mul_cos_le_re ha).1 (hsector_open y hy)
  simpa only [htarget.closure_eq, mem_ofPred_eq] using hmem

/-- A point `w` that is zero or whose argument has absolute value `β * π / 2` goes to the real axis
under the power coordinate `I * w ^ (1 / β)`: the boundary rays of the sector of opening `β * π`
become the real axis. -/
theorem im_I_mul_cpow_inv_eq_zero {w : ℂ} {β : ℝ} (hβ : 0 < β)
    (hw : w ≠ 0 → |w.arg| = β * Real.pi / 2) :
    (Complex.I * w ^ ((β⁻¹ : ℝ) : ℂ)).im = 0 := by
  by_cases hw0 : w = 0
  · simp [hw0, ofReal_ne_zero.mpr hβ.ne']
  · have heq : |w.arg * β⁻¹| = Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hβ), hw hw0]
      field_simp [hβ.ne']
    simp only [I_mul_im, cpow_ofReal_re]
    rw [← Real.cos_abs, heq, Real.cos_pi_div_two, mul_zero]

/-- For `0 ≤ β < 1`, the cone constant `cos (β π / 2)` is positive. -/
theorem cos_mul_pi_div_two_pos {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    0 < Real.cos (β * Real.pi / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- **Cone bound for a rotated real power.** If the phase `arg z * y` of the cosine formula for
the real part of `z ^ y` lies within `δ ≤ π` of `φ`, then `z ^ y`, rotated by `exp (-φ i)`, has
real part at least `cos δ` times `‖z‖ ^ y`. -/
theorem cos_mul_norm_rpow_le_re_exp_mul_cpow {z : ℂ} {y φ δ : ℝ} (h : |arg z * y - φ| ≤ δ)
    (hδ : δ ≤ Real.pi) :
    Real.cos δ * ‖z‖ ^ y ≤ (exp ((-φ : ℝ) * Complex.I) * z ^ (y : ℂ)).re := by
  have hre : (exp ((-φ : ℝ) * Complex.I) * z ^ (y : ℂ)).re =
      ‖z‖ ^ y * Real.cos (arg z * y - φ) := by
    simp only [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, cpow_ofReal_re, cpow_ofReal_im,
      Real.cos_neg, Real.sin_neg, Real.cos_sub]
    ring
  rw [hre, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg z) y)
  rw [← Real.cos_abs (arg z * y - φ)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hδ h

/-- In the closed right half-plane with `0 ≤ β ≤ 2`, the power `z ^ β` lies in the cone of real
part at least `cos (β π / 2)` times the norm. -/
theorem cos_mul_norm_le_re_cpow {z : ℂ} {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2) (hz : 0 ≤ z.re) :
    Real.cos (β * Real.pi / 2) * ‖z ^ (β : ℂ)‖ ≤ (z ^ (β : ℂ)).re := by
  have harg : |z.arg| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.mpr hz
  have h := cos_mul_norm_rpow_le_re_exp_mul_cpow (z := z) (y := β) (φ := 0)
    (δ := β * Real.pi / 2) (by
      rw [sub_zero, abs_mul, abs_of_nonneg hβ]
      nlinarith) (by nlinarith [Real.pi_pos])
  simpa [norm_cpow_real] using h

/-- In the closed upper half-plane with `0 ≤ β ≤ 2`, the power `z ^ β`, rotated by
`exp (-(β π / 2) i)`, lies in the cone of real part at least `cos (β π / 2)` times the norm. -/
theorem cos_mul_norm_le_re_exp_mul_cpow {z : ℂ} {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2)
    (hz : 0 ≤ z.im) :
    Real.cos (β * Real.pi / 2) * ‖z ^ (β : ℂ)‖ ≤
      (exp ((-(β * Real.pi / 2) : ℝ) * Complex.I) * z ^ (β : ℂ)).re := by
  rw [norm_cpow_real]
  refine cos_mul_norm_rpow_le_re_exp_mul_cpow (abs_le.mpr ⟨?_, ?_⟩) (by nlinarith [Real.pi_pos])
  · nlinarith [arg_nonneg_iff.mpr hz]
  · nlinarith [arg_le_pi z]

/-- For `|y| ≤ 1`, the principal power `z ^ y` has real part at least `cos (y π) ‖z‖ ^ y`: the
phase `arg z * y` of the cosine formula for its real part has modulus at most `|y| π ≤ π`. -/
theorem cos_mul_norm_rpow_le_re_cpow {z : ℂ} {y : ℝ} (hy : |y| ≤ 1) :
    Real.cos (y * Real.pi) * ‖z‖ ^ y ≤ (z ^ (y : ℂ)).re := by
  have h := cos_mul_norm_rpow_le_re_exp_mul_cpow (z := z) (φ := 0) (δ := |y| * Real.pi)
    (by
      rw [sub_zero, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_arg_le_pi z) (abs_nonneg y))
    (by nlinarith [Real.pi_pos])
  rw [← abs_of_pos Real.pi_pos, ← abs_mul, Real.cos_abs] at h
  simpa using h

/-- Rotating `z` by the angle `φ` multiplies its principal powers by `e^{iφs}`:
`(z e^{iφ})^s = e^{iφs} z^s`, provided the principal phase of `z e^{iφ}` is `arg z + φ` (for
`z = 0` this forces `φ = 0`). -/
theorem mul_exp_mul_I_cpow_of_arg_eq {z : ℂ} {φ : ℝ} (h : arg (z * exp (φ * I)) = arg z + φ)
    (s : ℂ) : (z * exp (φ * I)) ^ s = exp (φ * I * s) * z ^ s := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [zero_mul, arg_zero, zero_add] at h
    simp [← h]
  have hzφ : z * exp (φ * I) ≠ 0 := mul_ne_zero hz (exp_ne_zero _)
  have hlog : log (z * exp (φ * I)) = log z + φ * I := by
    apply Complex.ext
    · simp [log_re, norm_exp_ofReal_mul_I]
    · simp [log_im, h]
  rw [cpow_def_of_ne_zero hzφ, cpow_def_of_ne_zero hz, hlog, ← exp_add]
  congr 1
  ring

/-- `(-z)^s = e^{iπs} z^s` for `arg z ≤ 0`. For `z ≠ 0`, `-z` has the principal argument
`arg z + π`. The formula also holds at `z = 0`. -/
theorem neg_cpow_of_arg_nonpos {z : ℂ} (hz : arg z ≤ 0) (s : ℂ) :
    (-z) ^ s = exp (s * Real.pi * I) * z ^ s := by
  have harg : arg (-1) + arg z ∈ Ioc (-Real.pi) Real.pi := by
    rw [arg_neg_one]
    constructor <;> linarith [neg_pi_lt_arg z]
  rw [← neg_one_mul, mul_cpow harg, cpow_def_of_ne_zero (by norm_num), log_neg_one]
  congr 2
  ring

/-- `(-z)^s = e^{-iπs} z^s` for `0 < arg z`, so that `-z` has the principal argument
`arg z - π`. -/
theorem neg_cpow_of_arg_pos {z : ℂ} (hz : 0 < arg z) (s : ℂ) :
    (-z) ^ s = exp (-(s * Real.pi * I)) * z ^ s := by
  have hneg : arg (-z) = arg z - Real.pi := arg_neg_eq_arg_sub_pi_iff.2 <| by
    rcases (arg_nonneg_iff.1 hz.le).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, lt_of_not_ge fun hre ↦ hz.ne' (arg_eq_zero_iff.2 ⟨hre, h.symm⟩)⟩
  have h := neg_cpow_of_arg_nonpos (z := -z) (by rw [hneg]; linarith [arg_le_pi z]) s
  rw [neg_neg] at h
  rw [h, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- The principal phase of `z e^{mπi}` is `arg z + mπ` only for the rotations that keep it in
`(-π, π]`: `m = 0`; `m = 1`, for `z ≠ 0` with `arg z ≤ 0`; and `m = -1`, for `0 < arg z`. In the
last two cases `z e^{mπi} = -z`. -/
theorem eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * Real.pi * I)) = arg z + m * Real.pi) :
    m = 0 ∨ m = 1 ∧ z ≠ 0 ∧ arg z ≤ 0 ∧ z * exp (m * Real.pi * I) = -z ∨
      m = -1 ∧ 0 < arg z ∧ z * exp (m * Real.pi * I) = -z := by
  have h₁ := neg_pi_lt_arg (z * exp (m * Real.pi * I))
  have h₂ := arg_le_pi (z * exp (m * Real.pi * I))
  have h₃ := neg_pi_lt_arg z
  have h₄ := arg_le_pi z
  rw [h] at h₁ h₂
  have hm₁ : m < 2 := by
    have : (m : ℝ) < 2 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hm₂ : -2 < m := by
    have : (-2 : ℝ) < m := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · push_cast at h₁
    exact Or.inr (Or.inr ⟨rfl, by linarith, by simp [neg_mul, exp_neg]⟩)
  · exact Or.inl rfl
  · push_cast at h₂ h
    refine Or.inr (Or.inl ⟨rfl, ?_, by linarith, by simp⟩)
    rintro rfl
    simp only [zero_mul, arg_zero, zero_add] at h
    linarith [Real.pi_pos]

/-- A principal power splits across a quotient when the difference of the arguments lies
in `(-π, π]`. Either base may be zero. -/
theorem div_cpow_of_arg_sub_arg_mem {x y : ℂ}
    (h : arg x - arg y ∈ Set.Ioc (-Real.pi) Real.pi) (w : ℂ) :
    (x / y) ^ w = x ^ w / y ^ w := by
  rw [div_eq_mul_inv (x ^ w), ← cpow_neg]
  apply div_cpow_of_arg_div_add_arg_mem
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using arg_mem_Ioc y
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using arg_mem_Ioc (0 : ℂ)
  rw [(arg_div_eq_sub_arg_iff hx hy).2 h, sub_add_cancel]
  exact arg_mem_Ioc x

/-- A principal power splits across a quotient `x / y` with `Re x ≥ 0` and `Re y > 0`: the
arguments of `x` and `y⁻¹` add without crossing the branch cut. The corresponding rule for products
is `TauCeti.mul_cpow_of_re_pos`. -/
theorem div_cpow_of_re_nonneg_of_re_pos {x y : ℂ} (hx : 0 ≤ x.re) (hy : 0 < y.re) (w : ℂ) :
    (x / y) ^ w = x ^ w / y ^ w := by
  have hax := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hx)
  have hay := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  apply div_cpow_of_arg_sub_arg_mem
  constructor <;> linarith

end TauCeti

namespace Complex

/-- For `z` off the real axis, `(-z)^s = e^{-σsπi} z^s`, where `σ` is the sign of `Im z`: the factor
is `e^{-sπi}` in the upper and `e^{sπi}` in the lower half-plane. -/
theorem neg_cpow_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (s : ℂ) :
    (-z) ^ s = exp (-(Real.sign z.im * (s * Real.pi * I))) * z ^ s := by
  rcases hz.lt_or_gt with h | h
  · rw [TauCeti.neg_cpow_of_arg_nonpos (arg_neg_iff.mpr h).le, Real.sign_of_neg h, ofReal_neg,
      ofReal_one, neg_one_mul, neg_neg]
  · rw [TauCeti.neg_cpow_of_arg_pos (arg_pos_of_im_pos h), Real.sign_of_pos h, ofReal_one, one_mul]

/-- For `z` off the real axis, `e^{σsπi} z^{-s} = (-z)^{-s}`, where `σ` is the sign of `Im z`: the
phase factor `e^{sπi}` in the upper and `e^{-sπi}` in the lower half-plane turns the principal power
of `z` into that of `-z`. -/
theorem exp_sign_im_mul_cpow_neg {z : ℂ} (hz : z.im ≠ 0) (s : ℂ) :
    exp (Real.sign z.im * (s * Real.pi * I)) * z ^ (-s) = (-z) ^ (-s) := by
  rw [neg_cpow_of_im_ne_zero hz, neg_mul, neg_mul, mul_neg, neg_neg]

/-- `(i z)^s = e^{iπs/2} z^s` for `arg z ≤ π / 2`. For `z ≠ 0`, `i z` has the principal argument
`arg z + π / 2` (`Complex.arg_I_mul`). The formula also holds at `z = 0`. -/
theorem I_mul_cpow {z : ℂ} (hz : arg z ≤ Real.pi / 2) (s : ℂ) :
    (I * z) ^ s = exp (s * Real.pi * I / 2) * z ^ s := by
  rw [mul_cpow (by rw [arg_I]; constructor <;> linarith [neg_pi_lt_arg z, Real.pi_pos]), I_cpow]

/-- `(-i z)^s = e^{-iπs/2} z^s` for `-(π / 2) < arg z`. For `z ≠ 0`, `-i z` has the principal
argument `arg z - π / 2` (`Complex.arg_neg_I_mul`). The formula also holds at `z = 0`. -/
theorem neg_I_mul_cpow {z : ℂ} (hz : -(Real.pi / 2) < arg z) (s : ℂ) :
    (-I * z) ^ s = exp (-(s * Real.pi * I / 2)) * z ^ s := by
  rw [mul_cpow (by rw [arg_neg_I]; constructor <;> linarith [arg_le_pi z, Real.pi_pos]),
    neg_I_cpow]

/-- On the sector `|arg u| ≤ π - δ`, `δ > 0`, the power `(1 + u) ^ c` grows at most like
`(1 + ‖u‖) ^ max 0 c.re`. On the right half-plane `Complex.norm_one_add_cpow_le` gives the same
growth without the factor depending on `δ`. -/
theorem norm_one_add_cpow_le_of_abs_arg_le {u : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hu : |arg u| ≤ Real.pi - δ) (c : ℂ) :
    ‖(1 + u) ^ c‖ ≤ Real.exp (Real.pi * |c.im|) * Real.sin (δ / 2) ^ min 0 c.re *
      (1 + ‖u‖) ^ max 0 c.re := by
  have h := norm_one_add_ofReal_mul_exp_mul_I_cpow_le (θ := arg u) (by linarith)
    (norm_nonneg u) c
  rw [norm_mul_exp_arg_mul_I] at h
  refine h.trans ?_
  gcongr ?_ * ?_ * _
  exact Real.rpow_le_rpow_of_nonpos (TauCeti.sin_half_pos_of_abs_arg_le hδ hu)
    (sin_half_le_cos_half_arg_of_abs_arg_le hδ.le hu) (min_le_left _ _)

open Bornology Filter Topology in
/-- For `0 < r`, the principal power `z ↦ z ^ r` carries the filter at infinity in the closed
sector `|arg z| ≤ θ` to the filter at infinity in the closed sector `|arg w| ≤ r θ`. -/
theorem tendsto_cpow_cobounded_sector {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Tendsto (fun z : ℂ => z ^ (r : ℂ)) (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ θ})
      (cobounded ℂ ⊓ 𝓟 {w : ℂ | |arg w| ≤ r * θ}) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]
    exact (((tendsto_rpow_atTop hr).comp tendsto_norm_cobounded_atTop).mono_left
      inf_le_left).congr fun z => (norm_cpow_real z r).symm
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z (hz : |arg z| ≤ θ)
  rcases lt_or_ge (r * θ) Real.pi with h | h
  · have harg : arg z * r ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by nlinarith [neg_abs_le (arg z)],
      by nlinarith [le_abs_self (arg z)]⟩
    simp only [TauCeti.arg_cpow_of_arg_mul_mem_Ioc harg, abs_mul, abs_of_pos hr]
    nlinarith
  · exact (abs_arg_le_pi _).trans h

end Complex

end
