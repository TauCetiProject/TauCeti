/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The modified Bessel function of the first kind

This file defines the modified Bessel function of the first kind of real order `ν` at a real
argument `x`. For `x > 0`, it satisfies
`I_ν(x) = (x / 2) ^ ν ₀F₁(; ν + 1; x ^ 2 / 4) = ∑ⱼ (x / 2) ^ (2 j + ν) / (j! Γ(j + ν + 1))`,
and develops its basic real-variable theory, including the circle-integral representation of the
integer orders. It then defines `Complex.besselI ν z` of a complex order and a complex argument,
whose real part on the real axis is `Real.besselI`: a solution of the modified Bessel equation
`z² w'' + z w′ − (z² + ν²) w = 0`, which is Bessel's equation after the substitution `z ↦ i z`.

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

## The complex function

`Complex.besselI ν z = (z / 2) ^ ν ₀F₁(; ν + 1; (z / 2) ^ 2)` has the shape of Mathlib's
`Complex.besselJ ν z = (z / 2) ^ ν ₀F₁(; ν + 1; -(z / 2) ^ 2)`, with the principal complex power.
It is holomorphic in `z` on the slit plane, and entire in `z` for integer orders. The proofs of
its parity, recurrence, derivative and equation follow those of the corresponding statements for
`Complex.besselJ` in Mathlib's `Mathlib/Analysis/SpecialFunctions/Bessel.lean` and in
`TauCeti/Analysis/SpecialFunctions/Bessel/Basic.lean` and `Bessel/J.lean`.

* `Complex.besselI` — the modified Bessel function of the first kind `I_ν(z)` (DLMF 10.25.2).
* `Complex.hasSum_besselI` — the series `∑ⱼ (z / 2) ^ (2 j + ν) / (j! Γ(j + ν + 1))`, at every `ν`
  and `z`.
* `Complex.analyticOnNhd_besselI`, `Complex.analyticAt_besselI_int` — holomorphy on the slit plane,
  and on all of `ℂ` for integer orders.
* `Complex.besselI_neg_int` — `I_{-n}(z) = I_n(z)` for integer `n` (DLMF 10.27.1).
* `Complex.two_mul_self_mul_besselI`, `Complex.hasDerivAt_besselI`, `Complex.hasDerivAt_besselI'`,
  `Complex.besselI_sub_one_add_besselI_add_one` — the recurrences and derivatives
  `z I_{ν−1}(z) − z I_{ν+1}(z) = 2ν I_ν(z)`, `I_ν′(z) = I_{ν+1}(z) + (ν / z) I_ν(z)
  = I_{ν−1}(z) − (ν / z) I_ν(z)` and `I_{ν−1}(z) + I_{ν+1}(z) = 2 I_ν′(z)` (DLMF 10.29.1–10.29.2).
* `Complex.hasDerivAt_cpow_mul_besselI`, `Complex.hasDerivAt_cpow_neg_mul_besselI` — the
  derivatives of `z^ν I_ν(z)` and `z^{−ν} I_ν(z)` (DLMF 10.29.4 with `k = 1`).
* `Complex.besselI_ode` — the modified Bessel equation
  `z² I_ν'' + z I_ν′ − (z² + ν²) I_ν = 0` on the slit plane (DLMF 10.25.1).
* `Complex.besselI_eq_exp_mul_besselJ_I_mul`, `Complex.besselI_eq_exp_mul_besselJ_neg_I_mul` —
  `I_ν(z) = e^{∓νπi/2} J_ν(z e^{±πi/2})` (DLMF 10.27.6), for those `z` for which `z e^{±πi/2}` has
  principal argument `arg z ± π / 2`.
* `Complex.besselI_ofReal`, `Real.besselI_eq_re_besselI` — for real `ν` and `x ≥ 0`,
  `Complex.besselI ν x` is the real number `Real.besselI ν x`; at every real `x`, `Real.besselI ν x`
  is the real part of `Complex.besselI ν x`.

## References

* *NIST Digital Library of Mathematical Functions*, §10.25 (definition, power series and the
  modified Bessel equation), §10.27 (connection formulas), §10.29 (recurrence relations and
  derivatives) and §10.32 (integral representations).
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.25)–(9.31) and (9.34)–(9.36).
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.12.1)–(4.12.3).
* [mathlib4#43070](https://github.com/leanprover-community/mathlib4/pull/43070), whose proposed
  `Complex.besselI` formula both the real-part definition and `Complex.besselI` follow.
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

/-! ### The modified Bessel function of a complex argument -/

namespace Complex

/-- The modified Bessel function of the first kind `I_ν(z) = (z / 2) ^ ν ₀F₁(; ν + 1; (z / 2) ^ 2)`
(DLMF 10.25.2), of complex order `ν` at a complex argument `z`, with the principal complex power
and Mathlib's regularized hypergeometric function `₀F₁`. -/
@[pp_nodot]
def besselI (ν z : ℂ) : ℂ :=
  (z / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2)

/-- Unfolds `Complex.besselI` to the formula defining it. -/
theorem besselI_def (ν z : ℂ) :
    besselI ν z = (z / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) :=
  (rfl)

/-- `I_ν(0)` is `1` for `ν = 0` and `0` otherwise. -/
@[simp]
theorem besselI_zero (ν : ℂ) : besselI ν 0 = if ν = 0 then 1 else 0 := by
  split_ifs with h <;> simp [besselI_def, h, regularizedHGFunCoeff]

/-- `I_ν(z)` is the sum of its power series `∑ⱼ (z / 2) ^ (2 j + ν) / (j! Γ(j + ν + 1))` at every
complex order `ν` and argument `z`, including `z = 0` and the nonpositive integer poles of
`Γ(j + ν + 1)` (DLMF 10.25.2). -/
theorem hasSum_besselI (ν z : ℂ) :
    HasSum (fun j : ℕ => (z / 2) ^ (2 * j + ν) / (j ! * Gamma (j + ν + 1))) (besselI ν z) := by
  simpa [besselI_def] using hasSum_cpow_mul_regularizedHGFun_zero_singleton 1 ν (z / 2)

/-- `I_ν` is analytic outside the branch cut on the negative real axis. -/
@[fun_prop]
theorem analyticAt_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ (besselI ν) z := by
  fun_prop (disch := simpa [slitPlane] using hz) [besselI]

/-- `I_ν` is holomorphic on the slit plane. -/
@[fun_prop]
theorem analyticOnNhd_besselI (ν : ℂ) : AnalyticOnNhd ℂ (besselI ν) slitPlane :=
  fun _ hz ↦ analyticAt_besselI ν hz

/-- For an integer order, `I_{-n}(z) = I_n(z)` (DLMF 10.27.1). -/
theorem besselI_neg_int (n : ℤ) (z : ℂ) : besselI (-n) z = besselI n z := by
  wlog! hn : 0 ≤ n
  · simpa using (this (-n) z (by simpa using hn.le)).symm
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  push_cast
  have h : (z / 2) ^ (n : ℂ) = (z / 2) ^ (-n : ℂ) * ((z / 2) ^ 2) ^ n := by
    by_cases hz : z = 0
    · by_cases hn : n = 0 <;> simp [hz, hn]
    rw [← pow_mul, ← cpow_natCast, ← cpow_add _ _ (by simpa using hz)]
    grind
  rw [besselI_def, besselI_def, regularizedHGFun_zero_singleton_neg_nat_add_one, h]
  ring

/-- For an integer order `n`, `I_n` is analytic on all of `ℂ`. -/
@[fun_prop]
theorem analyticAt_besselI_int (n : ℤ) (z : ℂ) : AnalyticAt ℂ (besselI n) z := by
  wlog! hn : 0 ≤ n
  · have h : besselI (n : ℂ) = besselI ((-n : ℤ) : ℂ) :=
      funext fun w => by rw [Int.cast_neg, besselI_neg_int]
    rw [h]
    exact this (-n) z (by omega)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have h : besselI ((n : ℤ) : ℂ) =
      fun w ↦ (w / 2) ^ n * regularizedHGFun 0 {(n : ℂ) + 1} ((w / 2) ^ 2) := by
    ext w
    rw [besselI_def, Int.cast_natCast, cpow_natCast]
  rw [h]
  fun_prop

/-- For an integer order `n`, `I_n` is holomorphic on all of `ℂ`. -/
@[fun_prop]
theorem analyticOnNhd_besselI_int (n : ℤ) : AnalyticOnNhd ℂ (besselI n) .univ :=
  fun z _ ↦ analyticAt_besselI_int n z

/-- The three-term recurrence of DLMF 10.29.1: `2ν I_ν(z) = z I_{ν−1}(z) − z I_{ν+1}(z)`, at every
complex order and argument. -/
theorem two_mul_self_mul_besselI (ν z : ℂ) :
    2 * ν * besselI ν z = z * besselI (ν - 1) z - z * besselI (ν + 1) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [besselI_zero]
    split_ifs <;> simp_all
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h := regularizedHGFun_zero_singleton_eq_mul_add_mul ν ((z / 2) ^ 2)
  rw [besselI_def, besselI_def, besselI_def, sub_add_cancel, h, add_assoc, one_add_one_eq_two,
    cpow_sub _ _ hz2, cpow_add _ _ hz2, cpow_one]
  field_simp
  ring

/-- The derivative of the modified Bessel function on the slit plane:
`I_ν′(z) = I_{ν+1}(z) + (ν / z) I_ν(z)` (DLMF 10.29.2). -/
theorem hasDerivAt_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselI ν) (besselI (ν + 1) z + ν / z * besselI ν z) z := by
  have hz2 : z / 2 ∈ slitPlane := by simpa [slitPlane] using hz
  have hz0 : z / 2 ≠ 0 := slitPlane_ne_zero hz2
  have hd : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) z := (hasDerivAt_id' z).div_const 2
  have hpow : HasDerivAt (fun w : ℂ => (w / 2) ^ ν) (ν * (z / 2) ^ (ν - 1) * (1 / 2)) z :=
    hd.cpow_const hz2
  have hF : HasDerivAt (fun w : ℂ => regularizedHGFun 0 {ν + 1} ((w / 2) ^ 2))
      (regularizedHGFun 0 {ν + 1 + 1} ((z / 2) ^ 2) * (2 * (z / 2) ^ 1 * (1 / 2))) z :=
    (hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) ((z / 2) ^ 2)).comp z (hd.pow 2)
  refine (hpow.mul hF).congr_deriv ?_
  simp only [besselI_def, cpow_sub _ _ hz0, cpow_add _ _ hz0, cpow_one]
  field_simp
  ring

/-- The derivative of the modified Bessel function on the slit plane, in the form
`I_ν′(z) = I_{ν−1}(z) − (ν / z) I_ν(z)` (DLMF 10.29.2). -/
theorem hasDerivAt_besselI' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselI ν) (besselI (ν - 1) z - ν / z * besselI ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_besselI ν hz).congr_deriv ?_
  have h := two_mul_self_mul_besselI ν z
  field_simp
  linear_combination h

/-- The derivative of the modified Bessel function on the slit plane, as a value of `deriv`:
`I_ν′(z) = I_{ν+1}(z) + (ν / z) I_ν(z)`. -/
theorem deriv_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselI ν) z = besselI (ν + 1) z + ν / z * besselI ν z :=
  (hasDerivAt_besselI ν hz).deriv

/-- The second identity of DLMF 10.29.1: `I_{ν−1}(z) + I_{ν+1}(z) = 2 I_ν′(z)` on the slit plane. -/
theorem besselI_sub_one_add_besselI_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselI (ν - 1) z + besselI (ν + 1) z = 2 * deriv (besselI ν) z := by
  rw [deriv_besselI ν hz]
  have hz0 := slitPlane_ne_zero hz
  have h := two_mul_self_mul_besselI ν z
  field_simp
  linear_combination -h

/-- The modified Bessel equation (DLMF 10.25.1): on the slit plane, `I_ν` satisfies
`z² I_ν''(z) + z I_ν′(z) − (z² + ν²) I_ν(z) = 0`, for every complex order `ν`. -/
theorem besselI_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (besselI ν) z + z * deriv (besselI ν) z - (z ^ 2 + ν ^ 2) * besselI ν z =
      0 := by
  have hz0 := slitPlane_ne_zero hz
  have hd : deriv (besselI ν) =ᶠ[𝓝 z] fun w => besselI (ν + 1) w + ν / w * besselI ν w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact deriv_besselI ν hw
  have hI₁ := hasDerivAt_besselI' (ν + 1) hz
  rw [add_sub_cancel_right] at hI₁
  have h2 : HasDerivAt (fun w => besselI (ν + 1) w + ν / w * besselI ν w)
      ((besselI ν z - (ν + 1) / z * besselI (ν + 1) z) + ((0 * z - ν * 1) / z ^ 2 * besselI ν z +
        ν / z * (besselI (ν + 1) z + ν / z * besselI ν z))) z :=
    hI₁.add (((hasDerivAt_const z ν).div (hasDerivAt_id' z) hz0).mul (hasDerivAt_besselI ν hz))
  rw [Function.iterate_succ_apply', Function.iterate_one, hd.deriv_eq, h2.deriv,
    deriv_besselI ν hz]
  field_simp
  ring

/-- The derivative of `z^ν I_ν(z)` on the slit plane is `z^ν I_{ν−1}(z)` (DLMF 10.29.4 with
`k = 1`). -/
theorem hasDerivAt_cpow_mul_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ ν * besselI ν w) (z ^ ν * besselI (ν - 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := ν) hz).mul (hasDerivAt_besselI' ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- The derivative of `z^{−ν} I_ν(z)` on the slit plane is `z^{−ν} I_{ν+1}(z)` (DLMF 10.29.4 with
`k = 1`). -/
theorem hasDerivAt_cpow_neg_mul_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (-ν) * besselI ν w) (z ^ (-ν) * besselI (ν + 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := -ν) hz).mul (hasDerivAt_besselI ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- DLMF 10.27.6 with the upper signs: `I_ν(z) = e^{−νπi/2} J_ν(i z)` whenever `arg z ≤ π / 2`, so
that `i z` has the principal argument `arg z + π / 2`. -/
theorem besselI_eq_exp_mul_besselJ_I_mul (ν : ℂ) {z : ℂ} (hz : arg z ≤ π / 2) :
    besselI ν z = exp (-(ν * π * I / 2)) * besselJ ν (I * z) := by
  have harg : arg I + arg (z / 2) ∈ Set.Ioc (-π) π := by
    rw [arg_I, arg_div_ofNat]
    constructor <;> linarith [neg_pi_lt_arg z, Real.pi_pos]
  have hJ : besselJ ν (I * z) = (I * (z / 2)) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := by
    simp only [besselJ_def, mul_div_assoc, mul_pow, I_sq, neg_one_mul, neg_neg]
  rw [hJ, mul_cpow harg, I_cpow, besselI_def]
  simp [← mul_assoc, ← exp_add]

/-- DLMF 10.27.6 with the lower signs: `I_ν(z) = e^{νπi/2} J_ν(−i z)` whenever `−π / 2 < arg z`, so
that `−i z` has the principal argument `arg z − π / 2`. -/
theorem besselI_eq_exp_mul_besselJ_neg_I_mul (ν : ℂ) {z : ℂ} (hz : -(π / 2) < arg z) :
    besselI ν z = exp (ν * π * I / 2) * besselJ ν (-I * z) := by
  have harg : arg (-I) + arg (z / 2) ∈ Set.Ioc (-π) π := by
    rw [arg_neg_I, arg_div_ofNat]
    constructor <;> linarith [arg_le_pi z, Real.pi_pos]
  have hJ : besselJ ν (-I * z) =
      (-I * (z / 2)) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := by
    simp only [besselJ_def, mul_div_assoc, mul_pow, neg_sq, I_sq, neg_one_mul, neg_neg]
  rw [hJ, mul_cpow harg, neg_I_cpow, besselI_def]
  simp [← mul_assoc, ← exp_add]

/-- For a real order `ν` and `x ≥ 0`, `I_ν(x)` is real and equal to `Real.besselI ν x`. -/
theorem besselI_ofReal (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselI ν x = (Real.besselI ν x : ℂ) := by
  set F := regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (((x / 2) ^ 2 : ℝ) : ℂ)
  have hF : F = (F.re : ℂ) :=
    ext (ofReal_re _).symm (by rw [ofReal_im]; exact regularizedHGFun_zero_singleton_ofReal_im _ _)
  have hx2 : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by norm_cast
  have h1 : regularizedHGFun 0 {(ν : ℂ) + 1} (((x : ℂ) / 2) ^ 2) = F := by
    simp only [F]
    norm_cast
  rw [Real.besselI_eq_rpow_mul, besselI_def, h1, hF, hx2, ofReal_mul,
    ofReal_cpow (by positivity)]

end Complex

/-- At every real order `ν` and real argument `x`, `Real.besselI ν x` is the real part of
`Complex.besselI ν x`. -/
theorem Real.besselI_eq_re_besselI (ν x : ℝ) : Real.besselI ν x = (Complex.besselI ν x).re := by
  rw [Real.besselI_def, Complex.besselI_def]
