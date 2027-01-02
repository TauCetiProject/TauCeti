/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# The periods of `exp (π i ·)` and `exp (2 π i ·)`, and branches of the logarithm

Mathlib characterises equality of complex exponentials by `Complex.exp_eq_exp_iff_exists_int`:
`exp x = exp y` if and only if `x - y ∈ 2 π i ℤ`. This file records the forms of the sufficient
condition used for the factors `exp (π i x)` of theta series and modular forms, where the
period is `2` in the variable `x`, and for the additive character `e(x) = exp (2 π i x)`, where
the period is `1`. Conversely, if `exp (π x i)` is real for a real number `x`, then `x` is an
integer, and the parity of `x` is the sign of `exp (π x i)`. Multiplying by an integer power of
`q = exp (2 π i τ)` shifts the coefficient of `τ` in `exp (2 π i (x τ + y))`; for real `x` and `y`
and `τ` off the real axis, this exponential is `1` only when `x = 0` and `y` is an integer.
For every complex `τ`, `q` is the square of `exp (π i τ)` and has norm `exp (-2 π Im τ)`, from
which the norm of `exp (2 π i (x τ + y))` follows for real `x`; and `x ↦ exp (2 π i x)` is a
surjective homomorphism from `ℂ` onto the units of `ℂ` with kernel `ℤ`.

Two logarithms of the same number differ by `2 π i k` for an integer `k`, so dividing them by
`2 π i` and using them as coefficients of a vector `v` changes the result by `k • v`. Near
`z₀ ^ m`, the expression `log z₀ + (1 / m) log (t / z₀ ^ m)` is a logarithm of an `m`-th root of
`t`; it is continuous in `t` near `z₀ ^ m`, unlike the principal root. Likewise
`log z₀ + log (t / z₀)` is a logarithm of `t`, continuous in `t` near `z₀`.

## Main declarations

* `Complex.exp_pi_mul_I_mul_eq_of_sub_eq`: `exp (π i a) = exp (π i b)` whenever `a - b` is an
  even integer.
* `Complex.neg_one_zpow_eq_exp_intCast_mul_pi_mul_I`: `(-1) ^ n = exp (n π i)` for an integer `n`;
  `Complex.exp_intCast_mul_pi_mul_I`, `Complex.exp_neg_intCast_mul_pi_mul_I`:
  `exp (±n π i) = (-1) ^ n`.
* `Complex.exists_int_eq_of_exp_pi_mul_I_eq`: if `exp (π x i)` is real for real `x`, then
  `x` is an integer `k` and `exp (π x i) = (-1) ^ k`.
* `Complex.exp_two_pi_mul_I_mul_add_intCast`: `exp (2 π i (z + k)) = exp (2 π i z)` for an
  integer `k`.
* `Complex.exp_two_pi_mul_I_mul_eq_one_iff`: `exp (2 π i z) = 1` iff `z` is an integer.
* `Complex.exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff`: `exp (2 π i z) = exp (2 π i w)` iff
  `z - w` is an integer.
* `Complex.one_sub_exp_two_pi_mul_I_mul_mem_slitPlane_iff`: `exp (2 π i z)` avoids the ray
  `[1, ∞)` if and only if `0 < Im z` or `Re z` is not an integer.
* `Complex.exp_neg_two_pi_mul_I_mul_add_intCast`: `exp (-(2 π i (z + k))) = exp (-(2 π i z))` for
  an integer `k`.
* `Complex.exp_neg_two_pi_mul_I_mul_intCast_add_mul_I`: `exp (-2 π i (k + y i)) = exp (2 π y)` for
  an integer `k` and real `y`.
* `Complex.exp_neg_two_pi_mul_I_mul_eq_one_iff`: `exp (-2 π i z) = 1` iff `z` is an integer.
* `Complex.exp_neg_two_pi_mul_I_mul_ne_one_of_im_ne_zero`,
  `Complex.exp_neg_two_pi_mul_I_mul_ne_one_of_re_mem_Ioo`,
  `Complex.exp_neg_two_pi_mul_I_mul_intCast_add_ne_one_of_abs_re_lt_one`: pole-exclusion lemmas
  for `exp (-2 π i z) - 1` off the real axis, strictly between integers, and near an integer.
* `Complex.exp_two_pi_mul_I_mul_pow`: `(exp (2π i a)) ^ n = exp (2π i n a)` for `a : ℂ` and `n : ℕ`.
* `Complex.exists_int_eq_mul_of_exp_two_pi_mul_I_pow_eq_one`: if
  `exp (2 π i r) ^ n = 1`, then `n * r` is an integer, including `n = 0`.
* `Complex.exists_int_eq_mul_mem_Ico_of_exp_two_pi_mul_I_pow_eq_one`: for
  `0 ≤ r < 1` and positive `t`, that integer lies in `[0, t)`.
* `Complex.exp_two_pi_mul_I_mul_zpow_mul_exp`:
  `exp (2 π i τ) ^ k * exp (2 π i (x τ + y)) = exp (2 π i ((k + x) τ + y))` for an integer `k`
  and arbitrary complex `x`, `y` and `τ`.
* `Complex.norm_exp_two_pi_mul_I_mul_ofReal`: `‖exp (2 π i x)‖ = 1` for real `x`.
* `Complex.norm_exp_two_pi_mul_ofReal_mul_I`: the same with the factors ordered `2 π x i`;
  `Complex.norm_exp_two_pi_mul_ofReal_mul_ofReal_mul_I`: `‖exp (2 π a t i)‖ = 1` for real `a`, `t`.
* `Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq`: `exp (2 π i τ) = exp (π i τ) ^ 2`.
* `Complex.norm_exp_two_pi_mul_I_mul`: `‖q‖ = exp (-2 π Im τ)` for `q = exp (2 π i τ)`.
* `Complex.norm_exp_two_pi_mul_I_mul_eq_one_iff`: `‖exp (2 π i τ)‖ = 1` iff `τ` is real.
* `Complex.norm_exp_two_pi_mul_I_mul_ofReal_mul_add`: for real `x` and complex `y`,
  `‖exp (2 π i (x τ + y))‖ = exp (-2 π Im y) ‖q‖ ^ x`;
  `Complex.norm_exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal` is the case of real `y`, where the
  norm is `‖q‖ ^ x`.
* `Complex.norm_one_sub_exp_two_pi_mul_I_mul_ofReal`: `‖1 - exp (2 π i y)‖ = |2 sin (π y)|` for
  real `y`.
* `Complex.exp_two_pi_mul_I_mul_ofReal_eq_one_iff`: `exp (2 π i x) = 1` for real `x` if and
  only if `x` is an integer.
* `Complex.exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal_eq_one_iff`: for real `x` and `y` and
  `Im τ ≠ 0`, `exp (2 π i (x τ + y)) = 1` if and only if `x = 0` and `y` is an integer.
* `Complex.exists_div_two_pi_I_smul_eq_add_zsmul`: if `exp a = exp b`, then
  `(a / 2πi) • v = (b / 2πi) • v + k • v` for an integer `k`.
* `Complex.exp_log_add_inv_mul_log_div_pow`: `exp (log z₀ + (1 / m) log (t / z₀ ^ m))` is an
  `m`-th root of every `t ≠ 0`.
* `Complex.exp_log_add_log_div`: `log z₀ + log (t / z₀)` is a logarithm of every `t ≠ 0`.
* `TauCeti.expTwoPiIMulHom`: the exponential `x ↦ exp (2 π i x)` as a homomorphism from `ℂ`
  onto the units of `ℂ`, written additively (`TauCeti.surjective_expTwoPiIMulHom`), with kernel
  `ℤ` (`TauCeti.ker_expTwoPiIMulHom`).
* `TauCeti.expPiIMulHom`: the homomorphism `z ↦ exp (π i z)`, with period group `2 ℤ`.
  `TauCeti.exists_expPiIMulHom_eq` lifts a homomorphism from an abelian group with projective
  underlying ℤ-module. `TauCeti.exists_eq_two_mul_dual` describes homomorphisms killed by
  `expPiIMulHom` as twice integral ones.
* `Complex.eq_of_exp_eq_of_abs_im_sub_lt`, `Complex.eq_of_exp_eq_of_norm_sub_lt`: local
  injectivity of `exp` when `|(a - b).im| < 2 π` or `‖a - b‖ < 2 π`.
* `Complex.exp_ne_exp_neg`: an exponential differs from its reciprocal away from `π i ℤ`.
* `Function.forall_add_eq_cexp_mul_iff_exists_periodic`: a function has exponential multiplier
  under translation iff it factors as an exponential times a periodic function (Floquet form).
-/

public section

open Real

namespace Complex

/-- `exp (π i a) = exp (π i b)` whenever `a - b` is an even integer. -/
theorem exp_pi_mul_I_mul_eq_of_sub_eq {a b : ℂ} {m : ℤ} (h : a - b = 2 * m) :
    cexp (π * I * a) = cexp (π * I * b) :=
  exp_eq_exp_iff_exists_int.mpr ⟨m, by linear_combination (π * I) * h⟩

/-- The sign `(-1) ^ n` as an exponential: `(-1) ^ n = exp (n π i)` for an integer `n`. -/
theorem neg_one_zpow_eq_exp_intCast_mul_pi_mul_I (n : ℤ) : (-1 : ℂ) ^ n = cexp (n * (π * I)) := by
  rw [exp_intCast_mul, exp_pi_mul_I]

/-- `exp (n π i) = (-1) ^ n` for an integer `n`. -/
theorem exp_intCast_mul_pi_mul_I (n : ℤ) : cexp (n * π * I) = (-1) ^ n := by
  rw [neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, mul_assoc]

/-- `exp (-(n π i)) = (-1) ^ n` for an integer `n`. -/
theorem exp_neg_intCast_mul_pi_mul_I (n : ℤ) : cexp (-(n * π * I)) = (-1) ^ n := by
  rw [exp_neg, exp_intCast_mul_pi_mul_I, ← inv_zpow, inv_neg_one]

/-- If `exp (π x i)` is a real number `u` for a real number `x`, then `x` is an integer `k` with
`(-1) ^ k = u`. -/
theorem exists_int_eq_of_exp_pi_mul_I_eq {x u : ℝ} (h : cexp (↑(π * x) * I) = u) :
    ∃ k : ℤ, x = k ∧ ((k.negOnePow : ℤ) : ℝ) = u := by
  have hsin : Real.sin (π * x) = 0 := by
    rw [← exp_ofReal_mul_I_im, h, ofReal_im]
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
  have hx : x = k := by
    have := Real.pi_pos.ne'
    field_simp at hk
    linarith
  refine ⟨k, hx, ?_⟩
  have h2 : cexp (↑(π * x) * I) = (k.negOnePow : ℤ) := by
    rw [hx, show (↑(π * (k : ℝ)) : ℂ) * I = k * (π * I) by push_cast; ring, exp_intCast_mul,
      exp_pi_mul_I, Int.cast_negOnePow ℂ k]
  exact_mod_cast h2.symm.trans h

/-- `e(z + k) = e(z)` for `e(z) = exp (2 π i z)` and an integer `k`. -/
@[simp]
theorem exp_two_pi_mul_I_mul_add_intCast (z : ℂ) (k : ℤ) :
    cexp (2 * π * I * (z + k)) = cexp (2 * π * I * z) := by
  rw [mul_add, exp_add, mul_comm (2 * π * I) (k : ℂ), exp_int_mul_two_pi_mul_I, mul_one]

/-- `exp (2 π i z) = 1` if and only if `z` is an integer. -/
theorem exp_two_pi_mul_I_mul_eq_one_iff {z : ℂ} :
    cexp (2 * π * I * z) = 1 ↔ ∃ m : ℤ, z = m := by
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h
    exact ⟨k, mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination hk)⟩
  · rw [hm, mul_comm (2 * π * I : ℂ), exp_int_mul_two_pi_mul_I]

/-- `exp (2 π i z) = exp (2 π i w)` if and only if `z - w` is an integer: an exponent `r` with
`exp (2 π i r)` a given nonzero number is determined exactly up to adding an integer. -/
theorem exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff {z w : ℂ} :
    cexp (2 * π * I * z) = cexp (2 * π * I * w) ↔ ∃ m : ℤ, z = w + m := by
  rw [exp_eq_exp_iff_exists_int]
  refine exists_congr fun m ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  exact mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination h)

/-- `exp (-(2 π i (z + k))) = exp (-(2 π i z))` for an integer `k`. -/
@[simp]
theorem exp_neg_two_pi_mul_I_mul_add_intCast (z : ℂ) (k : ℤ) :
    cexp (-(2 * π * I * (z + k))) = cexp (-(2 * π * I * z)) := by
  have hsplit : -(2 * π * I * (z + k)) = (-k : ℤ) * (2 * π * I) + -(2 * π * I * z) := by
    push_cast; ring
  rw [hsplit, exp_add, exp_int_mul_two_pi_mul_I, one_mul]

/-- Along a vertical line at an integer abscissa `k`, `exp (-2 π i (k + i y)) = exp (2 π y)`. -/
@[simp]
theorem exp_neg_two_pi_mul_I_mul_intCast_add_mul_I (k : ℤ) (y : ℝ) :
    cexp (-(2 * π * I * ((k : ℂ) + (y : ℂ) * I))) = (Real.exp (2 * π * y) : ℂ) := by
  rw [add_comm (k : ℂ), exp_neg_two_pi_mul_I_mul_add_intCast]
  have hy : -(2 * π * I * ((y : ℂ) * I)) = ((2 * π * y : ℝ) : ℂ) := by
    calc -(2 * π * I * ((y : ℂ) * I)) = -2 * (π : ℂ) * (y : ℂ) * (I * I) := by ring
      _ = ((2 * π * y : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
  rw [hy, ofReal_exp]

/-- `exp (-2 π i z) = 1` if and only if `z` is an integer. -/
theorem exp_neg_two_pi_mul_I_mul_eq_one_iff {z : ℂ} :
    cexp (-2 * π * I * z) = 1 ↔ ∃ m : ℤ, z = m := by
  have hneg : (-2 * π * I : ℂ) * z = 2 * π * I * (-z) := by ring
  rw [hneg, exp_two_pi_mul_I_mul_eq_one_iff]
  exact ⟨fun ⟨m, hm⟩ => ⟨-m, by push_cast; linear_combination -hm⟩,
    fun ⟨m, hm⟩ => ⟨-m, by push_cast; linear_combination -hm⟩⟩

/-- `exp (-2 π i z) ≠ 1` off the real axis. -/
theorem exp_neg_two_pi_mul_I_mul_ne_one_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    cexp (-2 * π * I * z) ≠ 1 := fun h => by
  obtain ⟨m, rfl⟩ := exp_neg_two_pi_mul_I_mul_eq_one_iff.mp h
  exact hz (intCast_im m)

/-- `exp (-2 π i z) ≠ 1` whenever `Re z` lies strictly between two consecutive integers. -/
theorem exp_neg_two_pi_mul_I_mul_ne_one_of_re_mem_Ioo {z : ℂ} (j : ℤ)
    (hz : z.re ∈ Set.Ioo (j : ℝ) (j + 1)) : cexp (-2 * π * I * z) ≠ 1 := fun h => by
  obtain ⟨m, rfl⟩ := exp_neg_two_pi_mul_I_mul_eq_one_iff.mp h
  have h1 : (j : ℝ) < m := by simpa using hz.1
  have h2 : (m : ℝ) < (j + 1 : ℤ) := by push_cast; simpa using hz.2
  have : j < m := by exact_mod_cast h1
  have : m < j + 1 := by exact_mod_cast h2
  omega

/-- If `w ≠ 0` and `|Re w| < 1`, then `w` is not an integer, so `exp (-2 π i (k + w)) ≠ 1`. In
particular this holds for `0 < ‖w‖ < 1`. -/
theorem exp_neg_two_pi_mul_I_mul_intCast_add_ne_one_of_abs_re_lt_one (k : ℤ) {w : ℂ}
    (hw0 : w ≠ 0) (hw1 : |w.re| < 1) : cexp (-2 * π * I * ((k : ℂ) + w)) ≠ 1 := by
  simp only [add_comm (k : ℂ), neg_mul, exp_neg_two_pi_mul_I_mul_add_intCast]
  simp only [← neg_mul]
  intro h
  obtain ⟨m, rfl⟩ := exp_neg_two_pi_mul_I_mul_eq_one_iff.mp h
  rw [intCast_re] at hw1
  exact hw0 (by exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast hw1))

/-- Raising `e^{2π i a}` to a natural power `n` multiplies the exponent by `n`. -/
theorem exp_two_pi_mul_I_mul_pow (a : ℂ) (n : ℕ) :
    cexp (2 * π * I * a) ^ n = cexp (2 * π * I * n * a) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

/-- `qᵏ e^{2π i (x τ + y)} = e^{2π i ((k + x) τ + y)}` for `q = e^{2π i τ}`, an integer `k` and
arbitrary complex `x`, `y` and `τ`: multiplying by an integer power of `q` shifts the coefficient
of `τ`. -/
theorem exp_two_pi_mul_I_mul_zpow_mul_exp (k : ℤ) (x y τ : ℂ) :
    cexp (2 * π * I * τ) ^ k * cexp (2 * π * I * (x * τ + y)) =
      cexp (2 * π * I * ((k + x) * τ + y)) := by
  rw [← exp_intCast_mul, ← exp_add]
  ring_nf

/-- `‖e(x)‖ = 1` for `e(x) = exp (2 π i x)` and real `x`. -/
@[simp]
theorem norm_exp_two_pi_mul_I_mul_ofReal (x : ℝ) : ‖cexp (2 * π * I * x)‖ = 1 := by
  simp [norm_exp]

/-- `‖exp (2 π x i)‖ = 1` for real `x`: `norm_exp_two_pi_mul_I_mul_ofReal` with the factors in
the order of the holonomies `exp (2 π θ i)` of flat lines. -/
theorem norm_exp_two_pi_mul_ofReal_mul_I (x : ℝ) : ‖cexp (2 * π * x * I)‖ = 1 := by
  rw [mul_right_comm, norm_exp_two_pi_mul_I_mul_ofReal]

/-- `‖exp (2 π a t i)‖ = 1` for real `a` and `t`: the character `t ↦ exp (2 π a t i)` of `ℝ` with
frequency `a` has values of norm `1`. -/
theorem norm_exp_two_pi_mul_ofReal_mul_ofReal_mul_I (a t : ℝ) :
    ‖cexp (2 * π * a * t * I)‖ = 1 := by
  simpa [mul_assoc] using norm_exp_two_pi_mul_ofReal_mul_I (a * t)

/-- `q = exp (2 π i τ)` is the square of `exp (π i τ)`, for every complex `τ`. -/
theorem exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq (τ : ℂ) :
    cexp (2 * π * I * τ) = cexp (π * I * τ) ^ 2 := by
  rw [← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- `‖q‖ = exp (-2 π Im τ)` for `q = exp (2 π i τ)` and every complex `τ`. -/
theorem norm_exp_two_pi_mul_I_mul (τ : ℂ) :
    ‖cexp (2 * π * I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
  simp [norm_exp]

/-- The polar form of `q = exp (2 π i τ)`: `q = exp (2 π i Re τ) exp (-2 π Im τ)`. -/
theorem exp_two_pi_mul_I_mul_eq_exp_re_mul_exp_im (τ : ℂ) :
    cexp (2 * π * I * τ) = cexp (2 * π * I * τ.re) * (Real.exp (-(2 * π * τ.im)) : ℝ) := by
  rw [ofReal_exp, ← exp_add]
  congr 1
  conv_lhs => rw [← re_add_im τ]
  push_cast
  linear_combination (2 * π * (τ.im : ℂ)) * I_sq

/-- `exp (2 π i τ)` lies on the unit circle exactly when `τ` is real. -/
theorem norm_exp_two_pi_mul_I_mul_eq_one_iff {τ : ℂ} : ‖cexp (2 * π * I * τ)‖ = 1 ↔ τ.im = 0 := by
  rw [norm_exp_two_pi_mul_I_mul, Real.exp_eq_one_iff, neg_eq_zero,
    mul_eq_zero_iff_left (by positivity)]

/-- The number `exp (2 π i z)` lies on the ray `[1, ∞)` exactly when `Re z` is an integer and
`Im z ≤ 0`: `1 - exp (2 π i z)` lies in the slit plane if and only if `0 < Im z` or `Re z` is not
an integer. -/
theorem one_sub_exp_two_pi_mul_I_mul_mem_slitPlane_iff {z : ℂ} :
    1 - cexp (2 * π * I * z) ∈ slitPlane ↔ 0 < z.im ∨ ∀ m : ℤ, z.re ≠ m := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- if `Re z = m` and `Im z ≤ 0`, then `exp (2 π i z) = exp (-2 π Im z) ≥ 1`
    by_contra hz
    simp only [not_or, not_lt, not_forall, not_not] at hz
    obtain ⟨him, m, hm⟩ := hz
    have he : cexp (2 * π * I * z) = (Real.exp (-(2 * π * z.im)) : ℂ) := by
      conv_lhs => rw [← re_add_im z, hm, ofReal_intCast, add_comm, exp_two_pi_mul_I_mul_add_intCast]
      rw [ofReal_exp]
      congr 1
      push_cast
      rw [show 2 * π * I * (z.im * I) = 2 * π * z.im * (I * I) by ring, I_mul_I]
      ring
    rw [he, mem_slitPlane_iff] at h
    simp only [sub_re, one_re, ofReal_re, sub_im, one_im, ofReal_im, sub_zero, ne_eq,
      not_true_eq_false, or_false, sub_pos, Real.exp_lt_one_iff, neg_lt_zero] at h
    nlinarith [Real.pi_pos]
  rcases h with h | hz
  · -- for `0 < Im z`, `exp (2 π i z)` lies in the open unit disc
    have hn : ‖-cexp (2 * π * I * z)‖ < 1 := by
      rw [norm_neg, norm_exp_two_pi_mul_I_mul, Real.exp_lt_one_iff, neg_lt_zero]
      positivity
    simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one hn
  by_contra h
  rw [mem_slitPlane_iff, not_or, not_lt, not_not, sub_re, one_re, sub_im, one_im, zero_sub,
    neg_eq_zero] at h
  set x := (cexp (2 * π * I * z)).re
  have hx : 0 < x := by linarith [h.1]
  -- `exp (2 π i z)` is the positive real number `x = exp (2 π i w)` with `w = -i t`,
  -- `t = log x / (2 π)`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.log x / (2 * π) := ⟨_, rfl⟩
  have hw : 2 * π * I * ((t : ℂ) * -I) = (Real.log x : ℂ) := by
    rw [ht]
    push_cast
    field_simp
    rw [I_sq]
    ring
  have he : cexp (2 * π * I * z) = cexp (2 * π * I * ((t : ℂ) * -I)) := by
    rw [hw, ← ofReal_exp, Real.exp_log hx]
    exact Complex.ext (by simp [x]) (by simpa using h.2)
  obtain ⟨m, hm⟩ := exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff.mp he
  exact hz m (by simpa using congrArg re hm)

/-- `‖exp (2 π i (x τ + y))‖ = exp (-2 π Im y) ‖q‖ ^ x` for `q = exp (2 π i τ)`, real `x` and
complex `y` and `τ`. -/
theorem norm_exp_two_pi_mul_I_mul_ofReal_mul_add (x : ℝ) (y τ : ℂ) :
    ‖cexp (2 * π * I * (x * τ + y))‖ =
      Real.exp (-(2 * π * y.im)) * ‖cexp (2 * π * I * τ)‖ ^ x := by
  rw [norm_exp, norm_exp_two_pi_mul_I_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  simp
  ring

/-- `‖exp (2 π i (x τ + y))‖ = ‖q‖ ^ x` for `q = exp (2 π i τ)`, real `x` and `y` and complex
`τ`. -/
theorem norm_exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal (x y : ℝ) (τ : ℂ) :
    ‖cexp (2 * π * I * (x * τ + y))‖ = ‖cexp (2 * π * I * τ)‖ ^ x := by
  simp [norm_exp_two_pi_mul_I_mul_ofReal_mul_add]

/-- `‖1 - exp (2 π i y)‖ = |2 sin (π y)|` for real `y`. -/
theorem norm_one_sub_exp_two_pi_mul_I_mul_ofReal (y : ℝ) :
    ‖1 - cexp (2 * π * I * y)‖ = |2 * Real.sin (π * y)| := by
  -- Express the exponent as `I * ofReal (2 * π * y)` to match `norm_exp_I_mul_ofReal_sub_one`.
  have harg : (2 : ℂ) * π * I * y = I * ((2 * π * y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_sub_rev, harg, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  ring_nf

/-- `exp (2 π i x) = 1` for real `x` if and only if `x` is an integer. -/
theorem exp_two_pi_mul_I_mul_ofReal_eq_one_iff (x : ℝ) :
    cexp (2 * π * I * x) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [exp_two_pi_mul_I_mul_eq_one_iff (z := (x : ℂ))]
  exact_mod_cast Iff.rfl

/-- If the shift exponential has `n`-th power one, then `n * r` has an integral lift.
This also applies to `n = 0`. -/
theorem exists_int_eq_mul_of_exp_two_pi_mul_I_pow_eq_one (n : ℕ) (r : ℝ)
    (h : Complex.exp (2 * Real.pi * Complex.I * r) ^ n = 1) :
    ∃ z : ℤ, (n : ℝ) * r = z := by
  rw [exp_two_pi_mul_I_mul_pow] at h
  exact (exp_two_pi_mul_I_mul_ofReal_eq_one_iff _).mp (by simpa [mul_assoc] using h)

/-- For the normalized representative `0 ≤ r < 1`, the integral lift lies in the canonical
residue interval `0 ≤ z < t`. -/
theorem exists_int_eq_mul_mem_Ico_of_exp_two_pi_mul_I_pow_eq_one (t : ℕ+) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : Complex.exp (2 * Real.pi * Complex.I * r) ^ (t : ℕ) = 1) :
    ∃ z : ℤ, (t : ℝ) * r = z ∧ 0 ≤ z ∧ z < t := by
  obtain ⟨z, hz⟩ := exists_int_eq_mul_of_exp_two_pi_mul_I_pow_eq_one (t : ℕ) r h
  refine ⟨z, hz, ?_, ?_⟩
  · have hz0 : (0 : ℝ) ≤ z := by
      rw [← hz]
      exact mul_nonneg (by positivity) hr0
    exact_mod_cast hz0
  · have hzlt : (z : ℝ) < t := by
      rw [← hz]
      nlinarith [show (0 : ℝ) < t by positivity]
    exact_mod_cast hzlt

/-- Off the real axis, `exp (2 π i (x τ + y)) = 1` for real `x` and `y` if and only if `x = 0` and
`y` is an integer: the imaginary part `x Im τ` of `x τ + y` must vanish. This holds in both the
upper and the lower half-plane. -/
theorem exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal_eq_one_iff {x y : ℝ} {τ : ℂ}
    (hτ : τ.im ≠ 0) : cexp (2 * π * I * (x * τ + y)) = 1 ↔ x = 0 ∧ ∃ k : ℤ, y = k := by
  rw [exp_two_pi_mul_I_mul_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hx, k, hy⟩ ↦ ⟨k, by simp [hx, hy]⟩⟩
  have hx : x = 0 := by simpa [hτ] using congrArg im hk
  exact ⟨hx, k, by simpa [hx] using congrArg re hk⟩

/-- Two logarithms of the same number, divided by `2πi`, differ by an integer; so the vectors
`(a / 2πi) • v` and `(b / 2πi) • v` differ by an integer multiple of `v`. -/
theorem exists_div_two_pi_I_smul_eq_add_zsmul {E : Type*} [AddCommGroup E] [Module ℂ E]
    {a b : ℂ} (h : exp a = exp b) (v : E) :
    ∃ k : ℤ, (a / (2 * π * I)) • v = (b / (2 * π * I)) • v + k • v := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  rw [hk, ← Int.cast_smul_eq_zsmul ℂ, ← add_smul, add_div, mul_div_cancel_right₀ _ h2]

/-- A branch of the `m`-th root near `z₀ ^ m`: `exp (log z₀ + (1 / m) log (t / z₀ ^ m))` is an
`m`-th root of every `t ≠ 0`. -/
theorem exp_log_add_inv_mul_log_div_pow {m : ℕ} [NeZero m] {z₀ t : ℂ} (hz₀ : z₀ ≠ 0)
    (ht : t ≠ 0) : exp (log z₀ + (m : ℂ)⁻¹ * log (t / z₀ ^ m)) ^ m = t := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [← exp_natCast_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hm, one_mul, exp_add,
    exp_natCast_mul, exp_log hz₀, exp_log (div_ne_zero ht (pow_ne_zero m hz₀)),
    mul_div_cancel₀ _ (pow_ne_zero m hz₀)]

/-- A branch of the logarithm near `z₀ ≠ 0`: `log z₀ + log (t / z₀)` is a logarithm of every
`t ≠ 0`. Unlike the principal logarithm, it is holomorphic near `z₀` even when `z₀` lies on the
branch cut (`Complex.contDiffAt_log_add_log_div`). -/
theorem exp_log_add_log_div {z₀ t : ℂ} (hz₀ : z₀ ≠ 0) (ht : t ≠ 0) :
    exp (log z₀ + log (t / z₀)) = t := by
  rw [exp_add, exp_log hz₀, exp_log (div_ne_zero ht hz₀), mul_div_cancel₀ _ hz₀]

/-- Two complex numbers with equal exponentials whose imaginary parts differ by strictly less than
the period `2 π` are equal. -/
theorem eq_of_exp_eq_of_abs_im_sub_lt {a b : ℂ} (h : exp a = exp b)
    (him : |(a - b).im| < 2 * π) : a = b := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp h
  have him' : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
    have hsub : (a - b).im = k * (2 * π) := by simp [sub_eq_iff_eq_add'.mpr hk]
    simpa [hsub, abs_mul, abs_of_pos two_pi_pos] using him
  have hk0 : k = 0 :=
    Int.abs_lt_one_iff.mp (by exact_mod_cast lt_of_mul_lt_mul_right him' two_pi_pos.le)
  simp [hk, hk0]

/-- Two complex numbers within distance `2 π` with equal exponentials are equal. -/
theorem eq_of_exp_eq_of_norm_sub_lt {a b : ℂ} (h : exp a = exp b)
    (hnorm : ‖a - b‖ < 2 * π) : a = b :=
  eq_of_exp_eq_of_abs_im_sub_lt h ((abs_im_le_norm (a - b)).trans_lt hnorm)

/-- A complex exponential equals its reciprocal only at integer multiples of `π i`. -/
theorem exp_ne_exp_neg {z : ℂ} (hz : ∀ n : ℤ, z ≠ n * (π * I)) :
    exp z ≠ exp (-z) := by
  intro h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  exact hz n (by linear_combination hn / 2)

end Complex

namespace TauCeti

open Complex

/-- The exponential `x ↦ exp (2 π i x)` as a homomorphism from `ℂ` to the units of `ℂ`, written
additively. -/
noncomputable def expTwoPiIMulHom : ℂ →+ Additive ℂˣ :=
  expMonoidHom.toHomUnits.toAdditiveLeft.comp (AddMonoidHom.mulLeft (2 * π * I))

/-- `TauCeti.expTwoPiIMulHom` sends `x` to `exp (2 π i x)`. -/
@[simp]
theorem expTwoPiIMulHom_apply (x : ℂ) :
    expTwoPiIMulHom x = .ofMul (Units.mk0 (cexp (2 * π * I * x)) (exp_ne_zero _)) :=
  Units.ext rfl

/-- Every unit `t` of `ℂ` is `exp (2 π i x)` for some `x`, namely `x = log t / (2 π i)`. -/
theorem surjective_expTwoPiIMulHom : Function.Surjective expTwoPiIMulHom := by
  intro t
  refine ⟨log (t.toMul : ℂ) / (2 * π * I), ?_⟩
  rw [expTwoPiIMulHom_apply, ← ofMul_toMul t]
  congr 1
  ext
  simp [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log t.toMul.ne_zero]

/-- The kernel of `TauCeti.expTwoPiIMulHom` is `ℤ`, i.e., `AddSubgroup.zmultiples (1 : ℂ)`. -/
@[simp]
theorem ker_expTwoPiIMulHom : expTwoPiIMulHom.ker = AddSubgroup.zmultiples (1 : ℂ) := by
  ext x
  rw [AddMonoidHom.mem_ker, expTwoPiIMulHom_apply, ofMul_eq_zero, Units.ext_iff,
    Units.val_mk0, Units.val_one, exp_two_pi_mul_I_mul_eq_one_iff, AddSubgroup.mem_zmultiples_iff]
  simp [eq_comm]

open scoped ComplexConjugate

/-- The homomorphism `z ↦ exp(π i z)` from `ℂ` to `ℂˣ`, written additively. -/
noncomputable def expPiIMulHom : ℂ →+ Additive ℂˣ :=
  expTwoPiIMulHom.comp (AddMonoidHom.mulLeft (1 / 2 : ℂ))

/-- The value of the half-scaled exponential. -/
@[simp]
theorem expPiIMulHom_apply (z : ℂ) :
    expPiIMulHom z = .ofMul (Units.mk0 (exp (π * I * z)) (exp_ne_zero _)) := by
  rw [expPiIMulHom, AddMonoidHom.comp_apply, expTwoPiIMulHom_apply]
  apply Additive.toMul.injective
  apply Units.ext
  rw [toMul_ofMul, toMul_ofMul, Units.val_mk0, Units.val_mk0]
  congr 1
  rw [AddMonoidHom.coe_mulLeft]
  ring

/-- Every complex unit is a value of the half-scaled exponential. -/
theorem expPiIMulHom_surjective : Function.Surjective expPiIMulHom := by
  refine surjective_expTwoPiIMulHom.comp ?_
  rw [AddMonoidHom.coe_mulLeft]
  exact mul_left_surjective₀ (a := (1 / 2 : ℂ)) (by norm_num)

/-- The half-scaled exponential kills exactly the even integers. -/
theorem expPiIMulHom_eq_zero_iff {z : ℂ} : expPiIMulHom z = 0 ↔ ∃ n : ℤ, z = 2 * n := by
  rw [expPiIMulHom, AddMonoidHom.comp_apply, ← AddMonoidHom.mem_ker, ker_expTwoPiIMulHom,
    AddSubgroup.mem_zmultiples_iff]
  simp only [AddMonoidHom.coe_mulLeft, zsmul_eq_mul, mul_one]
  exact exists_congr fun n ↦ by rw [one_div, eq_inv_mul_iff_mul_eq₀ two_ne_zero, eq_comm]

/-- The half-scaled exponential sends an integer to the corresponding power of `-1`. -/
theorem expPiIMulHom_intCast (n : ℤ) : expPiIMulHom n = .ofMul ((-1) ^ n) := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [expPiIMulHom_apply, toMul_ofMul, toMul_ofMul, Units.val_mk0, Units.val_zpow_eq_zpow_val,
    Units.val_neg, Units.val_one, mul_comm, ← neg_one_zpow_eq_exp_intCast_mul_pi_mul_I]

/-- Conjugating a value of the half-scaled exponential negates the conjugate of its argument. -/
theorem map_conj_expPiIMulHom (z : ℂ) :
    Units.map (conjAe : ℂ →* ℂ) (expPiIMulHom z).toMul = (expPiIMulHom (-conj z)).toMul := by
  apply Units.ext
  simp [← exp_conj, conjAe_coe]

/-- A homomorphism to `ℂˣ` from an abelian group projective over `ℤ` has a logarithm. -/
theorem exists_expPiIMulHom_eq {A : Type*} [AddCommGroup A] [Module.Projective ℤ A]
    (f : A →+ Additive ℂˣ) : ∃ v : A →+ ℂ, ∀ x, expPiIMulHom (v x) = f x := by
  obtain ⟨v, hv⟩ := Module.projective_lifting_property expPiIMulHom.toIntLinearMap
    f.toIntLinearMap expPiIMulHom_surjective
  exact ⟨v.toAddMonoidHom, fun x ↦ LinearMap.congr_fun hv x⟩

/-- A homomorphism to `ℂ` that `expPiIMulHom` kills is twice an integral one. -/
theorem exists_eq_two_mul_dual {A : Type*} [AddCommGroup A] {v : A →+ ℂ}
    (h : ∀ x, expPiIMulHom (v x) = 0) : ∃ l : Module.Dual ℤ A, ∀ x, v x = 2 * (l x : ℂ) := by
  let i : ℤ →ₗ[ℤ] ℂ :=
    ((AddMonoidHom.mulLeft (2 : ℂ)).comp (Int.castAddHom ℂ)).toIntLinearMap
  have hi : Function.Injective i :=
    (mul_right_injective₀ two_ne_zero).comp Int.cast_injective
  have hf : ∀ x, ∃ n, i n = v.toIntLinearMap x :=
    fun x ↦ (expPiIMulHom_eq_zero_iff.mp (h x)).imp fun _ hn ↦ hn.symm
  exact ⟨LinearMap.codRestrictOfInjective v.toIntLinearMap i hi hf,
    fun x ↦ (LinearMap.codRestrictOfInjective_comp_apply v.toIntLinearMap i hi hf x).symm⟩

end TauCeti

namespace Function

open Complex

/-- **Floquet form.** A function satisfies `u(x + T) = e^{iTν} u(x)` for all `x` iff it is
`e^{iνx} P(x)` with `P` `T`-periodic. -/
theorem forall_add_eq_cexp_mul_iff_exists_periodic {T : ℝ} {u : ℝ → ℂ} {ν : ℂ} :
    (∀ x, u (x + T) = cexp (T * I * ν) * u x) ↔
      ∃ P : ℝ → ℂ, Function.Periodic P T ∧ ∀ x, u x = cexp (I * ν * x) * P x := by
  constructor
  · intro h
    refine ⟨fun x ↦ cexp (-(I * ν * x)) * u x, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [h x, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · rintro ⟨P, hP, hu⟩ x
    rw [hu, hu, hP x, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

end Function
