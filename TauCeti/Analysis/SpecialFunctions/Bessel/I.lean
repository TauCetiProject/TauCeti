/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The modified Bessel function of the first kind

This file defines the modified Bessel function of the first kind of real order `ν` at a real
argument `x`. For `x > 0`, it satisfies
`I_ν(x) = (x / 2) ^ ν ₀F₁(; ν + 1; x ^ 2 / 4) = ∑ⱼ (x / 2) ^ (2 j + ν) / (j! Γ(j + ν + 1))`,
and develops its basic real-variable theory, including the circle-integral representation of the
integer orders.

The definition follows the shape of Mathlib's `Complex.besselJ`: `Real.besselI ν x` is the real
part of `(x / 2) ^ ν * ₀F₁(; ν + 1; (x / 2) ^ 2)`, computed with the complex power and Mathlib's
regularized hypergeometric function `Complex.regularizedHGFun`. The regularization (dividing by
`Γ(j + ν + 1)` rather than by a Pochhammer symbol) makes the series meaningful for every real `ν`.
For `x > 0`, or for an integer order, the complex power is real and `Real.besselI ν x` is the
classical value. At `x = 0`, the definition is totalized to `1` for `ν = 0` and `0` otherwise;
these values agree with the classical continuous extension for nonnegative or integer orders.
For `x < 0` and non-integer `ν` the value is the real part of the principal branch, matching the
totalization of `Real.rpow`.

The modified Bessel functions appear in the densities of the noncentral chi-squared, von Mises and
von Mises–Fisher laws.

## Main declarations

* `Real.besselI` — the modified Bessel function of the first kind `I_ν(x)`.
* `Real.besselI_eq_rpow_mul` — `I_ν(x) = (x / 2) ^ ν * ₀F₁(; ν + 1; (x / 2) ^ 2)` with the real
  power.
* `Real.hasSum_besselI` — the series `∑ⱼ (x / 2) ^ (2 j + ν) / (j! Γ(j + ν + 1))`, at every real
  `x`.
* `Real.hasSum_besselI_natCast` — the series `∑ⱼ (x / 2) ^ (2 j + n) / (j! (j + n)!)` of a natural
  order `n`, at every real `x`.
* `Real.besselI_pos` — `I_ν(x) > 0` for `ν > -1` and `x > 0`.
* `Real.one_le_besselI_zero_left` — `I_0(x) ≥ 1` for every real `x`.
* `Real.besselI_zero_left_pos` — `I_0(x) > 0` for every real `x`.
* `Real.besselI_one_half` — `I_{1/2}(x) = √(2/(πx)) sinh x` for every real `x`
  (DLMF 10.39.1); both sides vanish for `x ≤ 0`.
* `Real.besselI_zero` — `I_0(0) = 1` and `I_ν(0) = 0` for `ν ≠ 0`.
* `Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero` — `(x / 2) ^ (-ν) I_ν(x) → 1 / Γ(ν + 1)` as
  `x → 0⁺`.
* `Real.continuousAt_besselI`, `Real.continuous_besselI_natCast`, `Real.measurable_besselI` —
  joint continuity away from `x = 0` (and at `x = 0` for `ν > 0`), continuity in `x` for natural
  orders, and joint measurability.
* `Real.hasDerivAt_besselI` — `I_ν'(x) = I_{ν+1}(x) + (ν / x) I_ν(x)`.
* `Real.hasDerivAt_rpow_neg_mul_besselI` — the derivative of `(x / 2) ^ (-ν) I_ν(x)`.
* `Real.besselI_sub_besselI` — the recurrence `I_{ν-1}(x) - I_{ν+1}(x) = (2 ν / x) I_ν(x)`.
* `Real.hasDerivAt_deriv_besselI` — for `x ≠ 0`,
  `I_ν''(x) = (1 + ν² / x²) I_ν(x) − I_ν'(x) / x`.
* `Real.besselI_ode` — `x² I_ν''(x) + x I_ν'(x) − (x² + ν²) I_ν(x) = 0` (DLMF §10.25.1)
  for all real `ν` and `x`, with totalized values at `x = 0`.
* `Real.integral_exp_mul_cos_mul_cos` — the circle integral
  `∫_{-π}^{π} e^{κ cos θ} cos (n θ) dθ = 2π I_n(κ)` for natural `n` and real `κ`.
* `Real.integral_exp_mul_cos_mul_cexp` — its complex form
  `∫_{-π}^{π} e^{κ cos θ} e^{i n θ} dθ = 2π I_{|n|}(κ)` for integer `n`, so the Fourier coefficients
  of `θ ↦ e^{κ cos θ}` are the values `I_{|n|}(κ)`.

## References

* *NIST Digital Library of Mathematical Functions*, §10.25 (definition and power series),
  §10.29 (recurrence relations and derivatives) and §10.32 (integral representations).
* [mathlib4#43070](https://github.com/leanprover-community/mathlib4/pull/43070), whose proposed
  `Complex.besselI` formula this real-part definition follows.
-/

public section

noncomputable section

open Filter
open scoped Nat Topology Real

namespace Real

/-- The modified Bessel function of the first kind `I_ν(x)` of real order `ν` at a real argument
`x`: the real part of `(x / 2) ^ ν * ₀F₁(; ν + 1; (x / 2) ^ 2)`, with the complex power and the
regularized hypergeometric function `₀F₁`. -/
@[pp_nodot]
def besselI (ν x : ℝ) : ℝ :=
  (((x : ℂ) / 2) ^ (ν : ℂ) * Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (((x : ℂ) / 2) ^ 2)).re

/-- Unfolds `Real.besselI` to the real part of the complex formula defining it. -/
theorem besselI_def (ν x : ℝ) :
    besselI ν x =
      (((x : ℂ) / 2) ^ (ν : ℂ) * Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (((x : ℂ) / 2) ^ 2)).re :=
  (rfl)

/-- `I_ν(x) = (x / 2) ^ ν * ₀F₁(; ν + 1; (x / 2) ^ 2)`, with the real power `Real.rpow` and the
(real) value of `₀F₁` at a real argument. -/
theorem besselI_eq_rpow_mul (ν x : ℝ) :
    besselI ν x =
      (x / 2) ^ ν * (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re := by
  have hF := Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1) ((x / 2) ^ 2)
  rw [besselI_def, rpow_def]
  push_cast at hF ⊢
  rw [Complex.mul_re, hF, mul_zero, sub_zero]

/-- For `x > 0`, the regularized hypergeometric value `₀F₁(; a; x² / 4)` is
`(x / 2) ^ (1 - a) * I_{a-1}(x)`. -/
theorem regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (Complex.regularizedHGFun 0 {(a : ℂ)} (x ^ 2 / 4 : ℝ)).re =
      (x / 2) ^ (1 - a) * besselI (a - 1) x := by
  have hx2 : 0 < x / 2 := by positivity
  have harg : (x / 2) ^ 2 = x ^ 2 / 4 := by ring
  rw [besselI_eq_rpow_mul, sub_add_cancel, ← mul_assoc, ← rpow_add hx2]
  simp [harg]

/-- `I_ν(0)` is `1` for `ν = 0` and `0` otherwise. -/
@[simp]
theorem besselI_zero (ν : ℝ) : besselI ν 0 = if ν = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, besselI_eq_rpow_mul]
  · simp [besselI_eq_rpow_mul, zero_rpow h]

/-- `I_ν(x)` is the sum of its power series `∑ⱼ (x / 2) ^ (2 j + ν) / (j! Γ(j + ν + 1))`. For
`x > 0` this is the classical series. The identity also holds at every real `x` for the totalization
of `besselI` and of `Real.rpow` fixed in the module docstring. -/
theorem hasSum_besselI (ν x : ℝ) :
    HasSum (fun j : ℕ => (x / 2) ^ (2 * j + ν) / (j ! * Gamma (j + ν + 1))) (besselI ν x) := by
  have h := Complex.hasSum_re
    (Complex.hasSum_cpow_mul_regularizedHGFun_zero_singleton 1 ν ((x : ℂ) / 2))
  rw [one_mul, ← besselI_def] at h
  convert h using 2 with j
  have hb : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  have he : 2 * (j : ℂ) + ν = ((2 * j + ν : ℝ) : ℂ) := by push_cast; ring
  have hd : (j ! : ℂ) * Complex.Gamma (j + ν + 1) = ((j ! * Gamma (j + ν + 1) : ℝ) : ℂ) := by
    push_cast [← Complex.Gamma_ofReal]
    ring
  rw [one_pow, one_mul, hb, he, hd, Complex.div_ofReal_re, ← rpow_def]

/-- The order-`1/2` modified Bessel function satisfies `I_{1/2}(x) = √(2/(πx)) sinh x`
(DLMF 10.39.1). Both sides vanish for `x ≤ 0` with the real totalizations. -/
theorem besselI_one_half (x : ℝ) : besselI (1 / 2) x = √(2 / (π * x)) * sinh x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcos : cos ((1 / 2 : ℝ) * π) = 0 := by rw [mul_comm, mul_one_div, cos_pi_div_two]
    have hs : 2 / (π * x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos pi_pos.le hx.le)
    have hp : (x / 2) ^ (1 / 2 : ℝ) = 0 := by
      rw [rpow_def_of_neg (div_neg_of_neg_of_pos hx (by norm_num)), hcos, mul_zero]
    rw [besselI_eq_rpow_mul, hp, sqrt_eq_zero_of_nonpos hs, zero_mul, zero_mul]
  · norm_num [besselI_zero]
  · have hb : 0 < x / 2 := by positivity
    have harg : 2 / (π * x) = 1 / (π * (x / 2)) := by ring
    have hc : √(2 / (π * x)) = 1 / (√π * √(x / 2)) := by
      rw [harg, sqrt_div zero_le_one, sqrt_one, sqrt_mul pi_pos.le]
    refine (hasSum_besselI (1 / 2) x).unique ((x.hasSum_sinh.mul_left _).congr_fun ?_)
    intro j
    have he : 2 * (j : ℝ) + 1 / 2 = 1 / 2 + ↑(2 * j : ℕ) := by push_cast; ring
    have hg : (j : ℝ) + 1 / 2 + 1 = ((j + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
    have hn : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [hc, he, rpow_add_natCast hb.ne', ← sqrt_eq_rpow]
    rw [hg, Gamma_nat_add_half_eq_factorial, hn, Nat.factorial_succ (2 * j + 1),
      Nat.factorial_succ j]
    rw [pow_succ (4 : ℝ), pow_succ x, div_pow, pow_mul (2 : ℝ)]
    norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ← pow_mul]
    field_simp
    simp only [sq_sqrt hb.le]
    ring

/-- For a natural order `n`, `I_n(x)` is the sum of its power series
`∑ⱼ (x / 2) ^ (2 j + n) / (j! (j + n)!)` at every real `x`, including `x ≤ 0`. -/
theorem hasSum_besselI_natCast (n : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => (x / 2) ^ (2 * j + n) / (j ! * (j + n)!)) (besselI n x) := by
  simpa only [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ← Nat.cast_add, rpow_natCast,
    Gamma_nat_eq_factorial] using hasSum_besselI (n : ℝ) x

/-- `I_ν(x)` is positive for `ν > -1` and `x > 0`. -/
theorem besselI_pos {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) : 0 < besselI ν x := by
  have hterm (j : ℕ) : 0 < (x / 2) ^ (2 * j + ν) / (j ! * Gamma (j + ν + 1)) := by
    have hj : 0 < (j : ℝ) + ν + 1 := by linarith [j.cast_nonneg (α := ℝ)]
    have := Gamma_pos_of_pos hj
    positivity
  exact hasSum_lt (f := 0) (i := 0) (fun j => (hterm j).le) (hterm 0) hasSum_zero
    (hasSum_besselI ν x)

/-- `I_0(x) ≥ 1` at every real `x`: the power series of `I_0` has nonnegative terms and leading
term `1`. In particular `I_0` never vanishes. -/
theorem one_le_besselI_zero_left (x : ℝ) : 1 ≤ besselI 0 x := by
  have h := hasSum_besselI_natCast 0 x
  simp only [Nat.cast_zero, add_zero, pow_mul] at h
  simpa using le_hasSum h 0 fun j _ => by positivity

/-- `I_0(x) > 0` at every real `x`. -/
theorem besselI_zero_left_pos (x : ℝ) : 0 < besselI 0 x :=
  zero_lt_one.trans_le (one_le_besselI_zero_left x)

private theorem continuous_regularizedHGFun_besselI :
    Continuous fun p : ℝ × ℝ =>
      (Complex.regularizedHGFun 0 {((p.1 + 1 : ℝ) : ℂ)} ((p.2 / 2) ^ 2 : ℝ)).re :=
  Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
    (f := fun p : ℝ × ℝ => (p.1 + 1, (p.2 / 2) ^ 2)) (by fun_prop)

/-- Near `0` from the right, `I_ν(x)` behaves like `(x / 2) ^ ν / Γ(ν + 1)`:
`(x / 2) ^ (-ν) I_ν(x) → 1 / Γ(ν + 1)` as `x → 0⁺`. The limit is `0` when `ν + 1` is a nonpositive
integer, where `1 / Γ` vanishes. -/
theorem tendsto_rpow_neg_mul_besselI_nhdsGT_zero (ν : ℝ) :
    Tendsto (fun x => (x / 2) ^ (-ν) * besselI ν x) (𝓝[>] 0) (𝓝 (Gamma (ν + 1))⁻¹) := by
  have hcont : Tendsto (fun x : ℝ =>
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re) (𝓝[>] 0)
      (𝓝 (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((0 / 2) ^ 2 : ℝ)).re) :=
    (continuous_regularizedHGFun_besselI.comp
      (f := fun x : ℝ => (ν, x)) (by fun_prop)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((0 / 2) ^ 2 : ℝ)).re =
      (Gamma (ν + 1))⁻¹ := by
    have hzero : ((0 / 2) ^ 2 : ℝ) = 0 := by norm_num
    rw [hzero, Complex.ofReal_zero, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
  rw [h0] at hcont
  refine hcont.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => ?_)
  have hx2 : 0 < x / 2 := by positivity
  dsimp only
  rw [besselI_eq_rpow_mul, ← mul_assoc, ← rpow_add hx2, neg_add_cancel, rpow_zero, one_mul]

/-- `I_ν(x)` is jointly continuous in the order `ν` and the argument `x` at every point with
`x ≠ 0`, and also at `x = 0` when `ν > 0`. -/
theorem continuousAt_besselI {ν x : ℝ} (h : x ≠ 0 ∨ 0 < ν) :
    ContinuousAt (fun p : ℝ × ℝ => besselI p.1 p.2) (ν, x) := by
  simp_rw [besselI_eq_rpow_mul]
  have hpow : ContinuousAt (fun p : ℝ × ℝ => (p.2 / 2) ^ p.1) (ν, x) :=
    (continuous_snd.div_const 2).continuousAt.rpow continuous_fst.continuousAt (by simpa using h)
  exact hpow.mul continuous_regularizedHGFun_besselI.continuousAt

/-- For a natural order `n`, `I_n` is continuous on all of `ℝ`. -/
theorem continuous_besselI_natCast (n : ℕ) : Continuous (besselI n) := by
  have h : besselI n = fun x => (x / 2) ^ n *
      (Complex.regularizedHGFun 0 {((n + 1 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re :=
    funext fun x => by rw [besselI_eq_rpow_mul, rpow_natCast]
  rw [h]
  exact (by fun_prop : Continuous fun x : ℝ => (x / 2) ^ n).mul
    (continuous_regularizedHGFun_besselI.comp (f := fun x : ℝ => ((n : ℝ), x)) (by fun_prop))

/-- `I_ν(x)` is jointly measurable in the order `ν` and the argument `x`. -/
@[fun_prop]
theorem measurable_besselI : Measurable fun p : ℝ × ℝ => besselI p.1 p.2 := by
  simp_rw [besselI_eq_rpow_mul]
  exact ((measurable_snd.div_const 2).pow measurable_fst).mul
    continuous_regularizedHGFun_besselI.measurable

/-- The derivative `I_ν'(x) = I_{ν+1}(x) + (ν / x) I_ν(x)` for `x ≠ 0`. -/
theorem hasDerivAt_besselI (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselI ν) (besselI (ν + 1) x + ν / x * besselI ν x) x := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have hpow := ((hasDerivAt_id' x).div_const 2).rpow_const (p := ν) (Or.inl hx2)
  have hF := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (ν + 1)
    ((x / 2) ^ 2)).comp x (((hasDerivAt_id' x).div_const 2).pow 2)
  refine ((hpow.mul hF).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Function.comp_apply, Pi.pow_apply, besselI_eq_rpow_mul]
  rw [besselI_eq_rpow_mul, besselI_eq_rpow_mul, rpow_sub_one hx2, rpow_add_one hx2]
  simp only [Function.comp_apply, Pi.pow_apply]
  push_cast
  field_simp
  ring

/-- The derivative of the normalized Bessel function `(x / 2) ^ (-ν) I_ν(x)` at a
nonzero argument is `(x / 2) ^ (-ν) I_{ν+1}(x)`. -/
theorem hasDerivAt_rpow_neg_mul_besselI (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (x / 2) ^ (-ν) * besselI ν x)
      ((x / 2) ^ (-ν) * besselI (ν + 1) x) x := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  convert (((hasDerivAt_id' x).div_const 2).rpow_const
    (p := -ν) (Or.inl hx2)).mul (hasDerivAt_besselI ν hx) using 1
  rw [rpow_sub_one hx2]
  field_simp
  ring

/-- The recurrence `I_{ν-1}(x) - I_{ν+1}(x) = (2 ν / x) I_ν(x)` for `x ≠ 0`. -/
theorem besselI_sub_besselI (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    besselI (ν - 1) x - besselI (ν + 1) x = 2 * ν / x * besselI ν x := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have hsub : ((ν - 1 + 1 : ℝ) : ℂ) = ν := by
    push_cast
    ring
  have hadd_two : ((ν + 1 + 1 : ℝ) : ℂ) = ν + 2 := by
    push_cast
    ring
  have hadd_one : ((ν + 1 : ℝ) : ℂ) = ν + 1 := by
    push_cast
    ring
  have h := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (ν : ℂ) (((x / 2) ^ 2 : ℝ) : ℂ))
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  rw [besselI_eq_rpow_mul, besselI_eq_rpow_mul, besselI_eq_rpow_mul,
    hsub, hadd_two, hadd_one, h, rpow_sub_one hx2, rpow_add_one hx2]
  field_simp
  ring

/-- For `x ≠ 0`, the second derivative of the modified Bessel function is
`I_ν''(x) = (1 + ν² / x²) I_ν(x) − I_ν'(x) / x` (DLMF §10.25.1).
At zero this formula can fail with totalized division: for `ν = 0` it gives `1`
instead of `I_0''(0) = 1/2`. -/
theorem hasDerivAt_deriv_besselI (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (besselI ν))
      ((1 + ν ^ 2 / x ^ 2) * besselI ν x - deriv (besselI ν) x / x) x := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ ν / y) (-ν / x ^ 2) x := by
    simpa only [id_eq, zero_mul, mul_one, zero_sub] using
      (hasDerivAt_const x ν).fun_div (hasDerivAt_id x) hx
  have hsecond : HasDerivAt (deriv (besselI ν))
      ((besselI (ν + 1 + 1) x + (ν + 1) / x * besselI (ν + 1) x) +
        (-ν / x ^ 2 * besselI ν x + ν / x * (besselI (ν + 1) x + ν / x * besselI ν x))) x := by
    refine ((hasDerivAt_besselI (ν + 1) hx).add
      (hdiv.mul (hasDerivAt_besselI ν hx))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (hasDerivAt_besselI ν hy).deriv
  have hrec : besselI ν x - besselI (ν + 1 + 1) x = 2 * (ν + 1) / x * besselI (ν + 1) x := by
    simpa only [add_sub_cancel_right] using besselI_sub_besselI (ν + 1) hx
  have hshift : besselI (ν + 1 + 1) x = besselI ν x - 2 * (ν + 1) / x * besselI (ν + 1) x := by
    rw [← hrec, sub_sub_cancel]
  convert hsecond using 1
  rw [(hasDerivAt_besselI ν hx).deriv, hshift]
  field

/-- The modified Bessel function `I_ν` satisfies the equation `x² I_ν'' + x I_ν′ −
(x² + ν²) I_ν = 0` away from `x = 0` (DLMF §10.25.1). The identity also holds at
`x = 0` with the totalized values of `besselI` and `deriv`. -/
theorem besselI_ode (ν x : ℝ) :
    x ^ 2 * deriv (deriv (besselI ν)) x + x * deriv (besselI ν) x -
      (x ^ 2 + ν ^ 2) * besselI ν x = 0 := by
  obtain rfl | hx := eq_or_ne x 0
  · by_cases hν : ν = 0 <;> simp [besselI_zero, hν]
  rw [(hasDerivAt_deriv_besselI ν hx).deriv]
  field

/-! ### The circle integral of the integer orders -/

section CircleIntegral

open Complex (I)

/-- **The circle integral of `I_n`, complex form.** For an integer `n` and real `κ`,
`∫_{-π}^{π} e^{κ cos θ} e^{i n θ} dθ = 2π I_{|n|}(κ)`: the `n`-th Fourier coefficient of
`θ ↦ e^{κ cos θ}` on `[-π, π]` is `I_{|n|}(κ)`. -/
theorem integral_exp_mul_cos_mul_cexp (κ : ℝ) (n : ℤ) :
    ∫ θ in -π..π, (exp (κ * cos θ) : ℂ) * Complex.exp (n * θ * I) =
      2 * π * besselI n.natAbs κ := by
  have h := Complex.hasSum_pow_div_factorial_integral_exp_mul_cos_mul_cexp (κ : ℂ) n
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_exp] at h
  refine h.unique ?_
  convert (Complex.hasSum_ofReal.mpr (hasSum_besselI_natCast n.natAbs κ)).mul_left (2 * (π : ℂ))
    using 2 with l
  push_cast
  ring

/-- **The circle integral of `I_n`.** For a natural order `n` and real `κ`,
`∫_{-π}^{π} e^{κ cos θ} cos (n θ) dθ = 2π I_n(κ)`, that is,
`I_n(κ) = (2π)⁻¹ ∫_{-π}^{π} e^{κ cos θ} cos (n θ) dθ`. -/
theorem integral_exp_mul_cos_mul_cos (κ : ℝ) (n : ℕ) :
    ∫ θ in -π..π, exp (κ * cos θ) * cos (n * θ) = 2 * π * besselI n κ := by
  have h := congrArg Complex.re (integral_exp_mul_cos_mul_cexp κ n)
  simp only [Int.cast_natCast, Int.natAbs_natCast] at h
  rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re
    ((by fun_prop : Continuous fun θ : ℝ =>
      (exp (κ * cos θ) : ℂ) * Complex.exp (n * θ * I)).intervalIntegrable _ _)] at h
  refine (intervalIntegral.integral_congr fun θ _ => ?_).trans (h.trans ?_)
  · rw [RCLike.re_to_complex, Complex.re_ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · simp [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]

end CircleIntegral

end Real
