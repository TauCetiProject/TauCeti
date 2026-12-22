/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
import TauCeti.Analysis.SpecialFunctions.PolynomialExp
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.NumberTheory.Transcendental.Lindemann.HermiteIntegral

/-!
# Perron's integrals for the Padé approximants of the exponential

Scaled by `(m + n)!`, the numerator and denominator `p = p_mn`, `q = q_mn` of the `[m/n]` Padé
approximant of `eᶻ` (`TauCeti.padeNum`, `TauCeti.padeDen`) are, for every complex `z`,

* `(m + n)! p(z) = ∫₀^∞ tⁿ (t + z)ᵐ e^{-t} dt`,
* `(m + n)! q(z) = ∫₀^∞ (t - z)ⁿ tᵐ e^{-t} dt`,

and the error of the approximant has the exact form

* `(m + n)! (eᶻ q(z) - p(z)) = (-1)ⁿ z^{m+n+1} ∫₀¹ uⁿ (1 - u)ᵐ e^{uz} du`.

The remainder makes the order condition `TauCeti.le_analyticOrderAt_padeDen_mul_exp_sub_padeNum`
quantitative: on the negative real axis `z = -x` the integrand is positive and bounded by
elementary means, which is how one bounds `e^{-x} - p(-x)/q(-x)` uniformly on `[0, ∞)`, for
instance for the reciprocals `1/∑_{k ≤ n} xᵏ/k!` of the Taylor sections (`m = 0`) and for the
`(m, 3m)` approximants. On `[-1, 1]` it is the starting point of Meinardus's asymptotics for the
error of best rational approximation of `eˣ`.

## Main results

* `TauCeti.factorial_mul_eval_padeNum_eq_integral`: the integral for `(m + n)! p_mn(z)`.
* `TauCeti.factorial_mul_eval_padeDen_eq_integral`: the integral for `(m + n)! q_mn(z)`.
* `TauCeti.factorial_mul_exp_mul_padeDen_sub_padeNum_eq_integral`: the exact remainder.

## Implementation notes

The integrals for `p` and `q` expand `(t + z)ᵐ` by the binomial theorem and use Euler's integral
`∫₀^∞ tᵏ e^{-t} dt = k!` (`TauCeti.integral_pow_mul_exp_neg_mul_Ioi`). For real `z` the remainder
follows from these by the substitution `t ↦ t + z` in the integral for `q`; for complex `z` that
substitution would move the path of integration, so the proof goes through algebra instead.
With `g(w) = wᵐ (z - w)ⁿ`, Hermite's integral (`Polynomial.hermiteIntegral_eq_sumIDeriv`) gives
`z ∫₀¹ e^{(1-t)z} g(tz) dt = eᶻ G(0) - G(z)` for the sum `G = g + g' + g'' + ⋯` of all derivatives
of `g`. By `Polynomial.integral_eval_add_mul_exp_neg_Ioi`, `G(a) = ∫₀^∞ g(t + a) e^{-t} dt`, and
at `a = 0` and `a = z` these are `(-1)ⁿ` times the integrals for `q(z)` and `p(z)`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, (5.1)–(5.2), p. 137. The integrand of the remainder is printed there as
  `uᵐ (1 - u)ⁿ`; the correct integrand `uⁿ (1 - u)ᵐ` is the one stated here, as `(m, n) = (1, 0)`
  shows: then `eᶻ - (1 + z) = z² ∫₀¹ (1 - u) e^{uz} du`.
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial Set
open scoped Nat

namespace TauCeti

/-- **Perron's integral for the Padé numerator.** For every complex `z`,
`(m + n)! p_mn(z) = ∫₀^∞ tⁿ (t + z)ᵐ e^{-t} dt`. -/
theorem factorial_mul_eval_padeNum_eq_integral (m n : ℕ) (z : ℂ) :
    ((m + n)! : ℂ) * (padeNum m n).eval z =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * ((t : ℂ) + z) ^ m * (Real.exp (-t) : ℂ) := by
  -- The `j`-th binomial term of the integrand, a multiple of `t^(m + n - j) e^{-t}`.
  have hint (j : ℕ) : Integrable (fun t : ℝ ↦ z ^ j * (m.choose j : ℂ) *
      ((t ^ (m + n - j) * Real.exp (-(1 * t)) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi _ one_pos).ofReal.const_mul _
  symm
  calc ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * ((t : ℂ) + z) ^ m * (Real.exp (-t) : ℂ)
      = ∫ t in Ioi (0 : ℝ), ∑ j ∈ Finset.range (m + 1),
          z ^ j * (m.choose j : ℂ) * ((t ^ (m + n - j) * Real.exp (-(1 * t)) : ℝ) : ℂ) := by
        congr 1
        funext t
        rw [add_comm, add_pow, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : m + n - j = n + (m - j) := by
          have := Finset.mem_range_succ_iff.1 hj
          omega
        push_cast
        rw [hjm, pow_add, one_mul]
        ring
    _ = ∑ j ∈ Finset.range (m + 1), z ^ j * (m.choose j : ℂ) * (m + n - j)! := by
        rw [integral_finsetSum _ fun j _ ↦ hint j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_complex_ofReal,
          integral_pow_mul_exp_neg_mul_Ioi _ one_pos]
        simp
    _ = ((m + n)! : ℂ) * (padeNum m n).eval z := by
        rw [padeNum_def, eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Finset.mem_range_succ_iff.1 hj
        have hchoose : (m.choose j : ℂ) * j ! * (m - j)! = m ! := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        rw [← hchoose]
        field_simp

/-- **Perron's integral for the Padé denominator.** For every complex `z`,
`(m + n)! q_mn(z) = ∫₀^∞ (t - z)ⁿ tᵐ e^{-t} dt`. -/
theorem factorial_mul_eval_padeDen_eq_integral (m n : ℕ) (z : ℂ) :
    ((m + n)! : ℂ) * (padeDen m n).eval z =
      ∫ t in Ioi (0 : ℝ), ((t : ℂ) - z) ^ n * (t : ℂ) ^ m * (Real.exp (-t) : ℂ) := by
  rw [padeDen_eq_padeNum_comp_neg_X, eval_comp, eval_neg, eval_X, add_comm m n,
    factorial_mul_eval_padeNum_eq_integral]
  congr 1
  funext t
  ring

/-- Hermite's integral of `g(w) = wᵐ (z - w)ⁿ` at `z` is `z^{m+n+1} ∫₀¹ uⁿ (1 - u)ᵐ e^{uz} du`. -/
private theorem hermiteIntegral_X_pow_mul_C_sub_X_pow (m n : ℕ) (z : ℂ) :
    hermiteIntegral (X ^ m * (C z - X) ^ n) z =
      z ^ (m + n + 1) * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * cexp (u * z) := by
  -- Substitute `u = 1 - t` on the right.
  have hsub : ∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * cexp (u * z) =
      ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) ^ n * (1 - ((1 - t : ℝ) : ℂ)) ^ m *
        cexp ((1 - t : ℝ) * z) := by
    rw [intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * cexp (u * z)) (1 : ℝ)]
    norm_num
  rw [hsub, hermiteIntegral_eq_exp_mul_integral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, Complex.real_smul]
  have hexp : cexp z * cexp (-(t * z)) = cexp (((1 - t : ℝ) : ℂ) * z) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  push_cast at hexp ⊢
  have hpow : (z - t * z) ^ n = z ^ n * (1 - (t : ℂ)) ^ n := by
    rw [← mul_pow]
    ring
  linear_combination (z * ((t : ℂ) * z) ^ m * (z ^ n * (1 - t) ^ n)) * hexp +
    (cexp z * z * ((t : ℂ) * z) ^ m * cexp (-(t * z))) * hpow

/-- **The exact remainder of the Padé approximant of `eᶻ`.** For every complex `z`,
`(m + n)! (eᶻ q_mn(z) - p_mn(z)) = (-1)ⁿ z^{m+n+1} ∫₀¹ uⁿ (1 - u)ᵐ e^{uz} du`. -/
theorem factorial_mul_exp_mul_padeDen_sub_padeNum_eq_integral (m n : ℕ) (z : ℂ) :
    ((m + n)! : ℂ) * (cexp z * (padeDen m n).eval z - (padeNum m n).eval z) =
      (-1) ^ n * z ^ (m + n + 1) *
        ∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * cexp (u * z) := by
  set g : ℂ[X] := X ^ m * (C z - X) ^ n with hg
  -- The sums of all derivatives of `g` at `0` and at `z` are `(-1)ⁿ` times Perron's integrals.
  have h0 : (sumIDeriv g).eval 0 = (-1) ^ n * (((m + n)! : ℂ) * (padeDen m n).eval z) := by
    rw [factorial_mul_eval_padeDen_eq_integral, ← integral_const_mul,
      ← integral_eval_add_mul_exp_neg_Ioi g 0]
    congr 1
    funext t
    simp only [hg, eval_mul, eval_pow, eval_X, eval_sub, eval_C, add_zero]
    rw [← neg_sub (t : ℂ) z, neg_pow]
    ring
  have hz : (sumIDeriv g).eval z = (-1) ^ n * (((m + n)! : ℂ) * (padeNum m n).eval z) := by
    rw [factorial_mul_eval_padeNum_eq_integral, ← integral_const_mul,
      ← integral_eval_add_mul_exp_neg_Ioi g z]
    congr 1
    funext t
    simp only [hg, eval_mul, eval_pow, eval_X, eval_sub, eval_C, sub_add_cancel_right]
    rw [neg_pow]
    ring
  have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [mul_assoc, ← hermiteIntegral_X_pow_mul_C_sub_X_pow, hermiteIntegral_eq_sumIDeriv, h0,
    hz]
  linear_combination (-(((m + n)! : ℂ) * (cexp z * (padeDen m n).eval z - (padeNum m n).eval z)))
    * hsq

end TauCeti
