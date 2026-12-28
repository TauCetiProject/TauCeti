/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
import TauCeti.Algebra.Polynomial.SumIteratedDerivative
import TauCeti.Analysis.Polynomial.Exp.Integral
import TauCeti.NumberTheory.Transcendental.Lindemann.HermiteIntegral

/-!
# Perron's integrals for the Padé approximants of the exponential

Let `p = padeNum m n` and `q = padeDen m n` be the numerator and the denominator of the `[m/n]`
Padé approximant of `eᶻ`. For every `z : ℂ`,

* `(m + n)! p(z) = ∫₀^∞ tⁿ (t + z)ᵐ e⁻ᵗ dt`,
* `(m + n)! q(z) = ∫₀^∞ (t - z)ⁿ tᵐ e⁻ᵗ dt`,
* `(m + n)! (eᶻ q(z) - p(z)) = (-1)ⁿ z^(m + n + 1) ∫₀¹ uⁿ (1 - u)ᵐ e^(u z) du`.

The last identity is an integral representation of the scaled residual `(m + n)! (eᶻ q(z) - p(z))`.
Dividing it by `(m + n)! q(z)` gives the error `eᶻ - p(z) / q(z)` of the approximant wherever
`q(z) ≠ 0`.

## Main results

* `TauCeti.factorial_mul_eval_padeNum_eq_integral`,
  `TauCeti.factorial_mul_eval_padeDen_eq_integral`: the integrals for numerator and denominator.
* `TauCeti.factorial_mul_exp_mul_eval_padeDen_sub_eval_padeNum`: the remainder.
* `TauCeti.factorial_mul_eval_padeDen_neg_ofReal` and
  `TauCeti.norm_factorial_mul_exp_neg_mul_eval_padeDen_sub_eval_padeNum` give real integrals
  at `z = -x` for real `x`.
* `TauCeti.norm_exp_neg_sub_pade_eq` divides the remainder integral scaled by `|x|^(m+n+1)`
  by the absolute value of the denominator integral when `q(-x) ≠ 0`.

## Implementation notes

The integral of `P(t) e⁻ᵗ` over `(0, ∞)` is `(sumIDeriv P)(0)`, where `sumIDeriv P` is the sum
`P + P' + P'' + ⋯`. With `Q = (X - z)ⁿ Xᵐ` the two integrals are therefore `(sumIDeriv Q)(z)` and
`(sumIDeriv Q)(0)`, and the remainder is Hermite's integral `Polynomial.hermiteIntegral Q z`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, (5.1)–(5.2), p. 137. The integrand of the remainder is printed there with
  the exponents of `u` and `1 - u` interchanged.
-/

public section

open MeasureTheory Polynomial Set
open scoped Nat

namespace TauCeti

/-- The scaled numerator is the value at `0` of the sum of the derivatives of `Xⁿ (X + z)ᵐ`. -/
private theorem factorial_mul_eval_padeNum_eq_sumIDeriv (m n : ℕ) (z : ℂ) :
    ((m + n)! : ℂ) * (padeNum m n).eval z =
      (sumIDeriv (X ^ n * (X + C z) ^ m)).eval 0 := by
  have hP : (X ^ n * (X + C z) ^ m : ℂ[X]) =
      ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℂ) * z ^ k) • X ^ (m + n - k) := by
    rw [add_comm X, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hexp : m + n - k = n + (m - k) := by omega
    rw [hexp, smul_eq_C_mul, pow_add, map_mul, map_pow, map_natCast]
    ring
  rw [factorial_mul_eval_padeNum, hP, map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, eval_smul, eval_zero_sumIDeriv_X_pow, smul_eq_mul]
  ring

/-- **Perron's integral for the numerator**:
`(m + n)! p(z) = ∫₀^∞ tⁿ (t + z)ᵐ e⁻ᵗ dt` for the `[m/n]` Padé approximant `p / q` of `eᶻ`. -/
theorem factorial_mul_eval_padeNum_eq_integral (m n : ℕ) (z : ℂ) :
    ((m + n)! : ℂ) * (padeNum m n).eval z =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * ((t : ℂ) + z) ^ m * (Real.exp (-t) : ℂ) := by
  rw [factorial_mul_eval_padeNum_eq_sumIDeriv, ← integral_eval_mul_exp_neg_Ioi]
  simp

/-- **Perron's integral for the denominator**:
`(m + n)! q(z) = ∫₀^∞ (t - z)ⁿ tᵐ e⁻ᵗ dt` for the `[m/n]` Padé approximant `p / q` of `eᶻ`. -/
theorem factorial_mul_eval_padeDen_eq_integral (m n : ℕ) (z : ℂ) :
    ((m + n)! : ℂ) * (padeDen m n).eval z =
      ∫ t in Ioi (0 : ℝ), ((t : ℂ) - z) ^ n * (t : ℂ) ^ m * (Real.exp (-t) : ℂ) := by
  rw [padeDen_eq_padeNum_comp_neg_X, eval_comp, eval_neg, eval_X, add_comm m n,
    factorial_mul_eval_padeNum_eq_integral]
  simp only [← sub_eq_add_neg, mul_comm ((_ : ℂ) ^ m)]

/-- **The remainder of the Padé approximants of the exponential**:
`(m + n)! (eᶻ q(z) - p(z)) = (-1)ⁿ z^(m + n + 1) ∫₀¹ uⁿ (1 - u)ᵐ e^(u z) du` for the `[m/n]`
approximant `p / q`. -/
theorem factorial_mul_exp_mul_eval_padeDen_sub_eval_padeNum (m n : ℕ) (z : ℂ) :
    ((m + n)! : ℂ) * (Complex.exp z * (padeDen m n).eval z - (padeNum m n).eval z) =
      (-1) ^ n * z ^ (m + n + 1) *
        ∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * Complex.exp (u * z) := by
  set Q : ℂ[X] := (X - C z) ^ n * X ^ m with hQ
  have hp : ((m + n)! : ℂ) * (padeNum m n).eval z = (sumIDeriv Q).eval z := by
    have hcomp : (X ^ n * (X + C z) ^ m : ℂ[X]) = taylor z Q := by simp [hQ]
    rw [factorial_mul_eval_padeNum_eq_sumIDeriv, hcomp, ← taylor_sumIDeriv, taylor_eval, zero_add]
  have hq : ((m + n)! : ℂ) * (padeDen m n).eval z = (sumIDeriv Q).eval 0 := by
    rw [factorial_mul_eval_padeDen_eq_integral, ← integral_eval_mul_exp_neg_Ioi]
    simp [hQ]
  rw [mul_sub, mul_left_comm, hq, hp, ← hermiteIntegral_eq_sumIDeriv,
    hermiteIntegral_eq_exp_mul_integral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  -- reflect the interval of integration, `u = 1 - t`
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ ↦ Complex.exp z * (z * (Complex.exp (-(t • z)) * Q.eval (t • z)))) 1
  rw [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hu : (((1 - u : ℝ) : ℂ) * z - z) ^ n = (-1) ^ n * (u : ℂ) ^ n * z ^ n := by
    rw [← mul_pow, ← mul_pow]
    push_cast
    ring
  have he : Complex.exp (u * z) = Complex.exp z * Complex.exp (-(((1 - u : ℝ) : ℂ) * z)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hQ, Complex.real_smul, eval_mul, eval_pow, eval_sub, eval_X, eval_C, hu, he,
    mul_pow ((1 - u : ℝ) : ℂ)]
  push_cast
  ring

/-- The scaled denominator of the `[m/n]` Padé approximant of `eᶻ` at `-x` is the real integral
`(m + n)! q(-x) = ∫₀^∞ (t + x)ⁿ tᵐ e⁻ᵗ dt`. -/
theorem factorial_mul_eval_padeDen_neg_ofReal (m n : ℕ) (x : ℝ) :
    ((m + n)! : ℂ) * (padeDen m n).eval (-(x : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), (t + x) ^ n * t ^ m * Real.exp (-t) : ℝ) : ℂ) := by
  rw [factorial_mul_eval_padeDen_eq_integral, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  push_cast
  ring

private theorem padeRemainder_integral_ofReal (m n : ℕ) (x : ℝ) :
    (∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * Complex.exp (u * -(x : ℂ))) =
      ((∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  push_cast
  ring_nf

/-- The scaled residual of the `[m/n]` Padé approximant `p / q` of `eᶻ` at `-x` is the real
integral `(m + n)! (e⁻ˣ q(-x) - p(-x)) = (-1)^(m + 1) ∫₀^x tⁿ (x - t)ᵐ e⁻ᵗ dt`. -/
theorem factorial_mul_exp_neg_mul_eval_padeDen_sub_eval_padeNum_neg_ofReal (m n : ℕ) (x : ℝ) :
    ((m + n)! : ℂ) * ((Real.exp (-x) : ℂ) * (padeDen m n).eval (-(x : ℂ)) -
        (padeNum m n).eval (-(x : ℂ))) =
      (-1) ^ (m + 1) *
        ((∫ t in (0 : ℝ)..x, t ^ n * (x - t) ^ m * Real.exp (-t) : ℝ) : ℂ) := by
  have hexp : (Real.exp (-x) : ℂ) = Complex.exp (-(x : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hexp, factorial_mul_exp_mul_eval_padeDen_sub_eval_padeNum]
  -- substitute `t = u x` to pass from `[0, 1]` to `[0, x]`
  have hsub : x ^ (m + n + 1) *
      ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) =
        ∫ t in (0 : ℝ)..x, t ^ n * (x - t) ^ m * Real.exp (-t) := by
    have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun t : ℝ ↦ t ^ n * (x - t) ^ m * Real.exp (-t)) x
    have hcongr : (∫ u in (0 : ℝ)..1, (u * x) ^ n * (x - u * x) ^ m * Real.exp (-(u * x))) =
        x ^ (m + n) * ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show x - u * x = x * (1 - u) by ring, mul_pow, mul_pow, pow_add]
      ring
    rw [zero_mul, one_mul, smul_eq_mul, hcongr] at h
    rw [pow_succ', mul_assoc, h]
  rw [padeRemainder_integral_ofReal, ← hsub]
  push_cast
  rw [neg_pow, neg_pow (x : ℂ)]
  have h2 : ((-1 : ℂ) ^ n) * (-1) ^ (m + n + 1) = (-1) ^ (m + 1) := by
    rw [← pow_add, show n + (m + n + 1) = (m + 1) + 2 * n by ring, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  linear_combination (x : ℂ) ^ (m + n + 1) *
    ((∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) : ℝ) : ℂ) * h2

/-- **The remainder of the Padé approximants on the real axis**: for real `x`,
`‖(m + n)! (e^{-x} q(-x) - p(-x))‖ = |x|^(m + n + 1) ∫₀¹ uⁿ (1 - u)ᵐ e^{-ux} du` for the `[m/n]`
Padé approximant `p / q` of the exponential. -/
theorem norm_factorial_mul_exp_neg_mul_eval_padeDen_sub_eval_padeNum (m n : ℕ) (x : ℝ) :
    ‖((m + n)! : ℂ) * (Complex.exp (-(x : ℂ)) * (padeDen m n).eval (-(x : ℂ)) -
        (padeNum m n).eval (-(x : ℂ)))‖ =
      |x| ^ (m + n + 1) * ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) := by
  have hI : 0 ≤ ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) :=
    intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ by
      obtain ⟨hu₀, hu₁⟩ := mem_Icc.mp hu
      have : 0 ≤ 1 - u := sub_nonneg.2 hu₁
      positivity
  rw [factorial_mul_exp_mul_eval_padeDen_sub_eval_padeNum,
    padeRemainder_integral_ofReal]
  simp [norm_pow, abs_of_nonneg hI]

/-- At every real argument `-x` where the denominator is nonzero, the Padé error is the
scaled remainder integral divided by the absolute value of the denominator integral. -/
theorem norm_exp_neg_sub_pade_eq (m n : ℕ) {x : ℝ}
    (hq : (padeDen m n).eval (-(x : ℂ)) ≠ 0) :
    ‖(Real.exp (-x) : ℂ) - (padeNum m n).eval (-(x : ℂ)) / (padeDen m n).eval (-(x : ℂ))‖ =
      |x| ^ (m + n + 1) * (∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x))) /
        |∫ t in Ioi (0 : ℝ), (t + x) ^ n * t ^ m * Real.exp (-t)| := by
  let q := (padeDen m n).eval (-(x : ℂ))
  let r := Complex.exp (-(x : ℂ)) * q - (padeNum m n).eval (-(x : ℂ))
  let c : ℂ := (m + n)!
  have hc : c ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  calc
    _ = ‖r / q‖ := by
      have hq' : q ≠ 0 := hq
      rw [show r / q = Complex.exp (-(x : ℂ)) - (padeNum m n).eval (-(x : ℂ)) / q by
        unfold r
        rw [sub_div, mul_div_cancel_right₀ _ hq'], Complex.ofReal_exp, Complex.ofReal_neg]
    _ = ‖c * r / (c * q)‖ := by rw [mul_div_mul_left _ _ hc]
    _ = ‖c * r‖ / ‖c * q‖ := norm_div _ _
    _ = _ := by
      unfold c r q
      rw [norm_factorial_mul_exp_neg_mul_eval_padeDen_sub_eval_padeNum,
        factorial_mul_eval_padeDen_neg_ofReal, Complex.norm_real, Real.norm_eq_abs]

end TauCeti
