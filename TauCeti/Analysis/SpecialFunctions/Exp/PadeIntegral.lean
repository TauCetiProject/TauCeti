/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade
import TauCeti.Algebra.Polynomial.SumIteratedDerivative
import TauCeti.Analysis.Polynomial.ExpIntegral
import TauCeti.NumberTheory.Transcendental.Lindemann.HermiteIntegral

/-!
# Perron's integrals for the Padé approximants of the exponential

Let `p = padeNum m n` and `q = padeDen m n` be the numerator and the denominator of the `[m/n]`
Padé approximant of `eᶻ`. For every `z : ℂ`,

* `(m + n)! p(z) = ∫₀^∞ tⁿ (t + z)ᵐ e⁻ᵗ dt`,
* `(m + n)! q(z) = ∫₀^∞ (t - z)ⁿ tᵐ e⁻ᵗ dt`,
* `(m + n)! (eᶻ q(z) - p(z)) = (-1)ⁿ z^(m + n + 1) ∫₀¹ uⁿ (1 - u)ᵐ e^(u z) du`.

The last identity gives the error of the approximant in closed form.

## Main results

* `TauCeti.factorial_mul_eval_padeNum_eq_integral`,
  `TauCeti.factorial_mul_eval_padeDen_eq_integral`: the integrals for numerator and denominator.
* `TauCeti.factorial_mul_exp_mul_eval_padeDen_sub_eval_padeNum`: the remainder.
* `TauCeti.pade_integral_and_remainder`: the three identities together.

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

/-- The numerator of the `[m/n]` Padé approximant of the exponential, scaled by `(m + n)!`:
`(m + n)! p(z) = ∑_{k ≤ m} C(m, k) (m + n - k)! zᵏ`. -/
theorem factorial_mul_eval_padeNum (m n : ℕ) (z : ℂ) :
    ((m + n)! : ℂ) * (padeNum m n).eval z =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (m + n - k)! * z ^ k := by
  rw [padeNum_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have : ((m + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℂ hkm]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  field_simp

/-- The denominator of the `[m/n]` Padé approximant of the exponential, scaled by `(m + n)!`:
`(m + n)! q(z) = ∑_{k ≤ n} C(n, k) (m + n - k)! (-z)ᵏ`. -/
theorem factorial_mul_eval_padeDen (m n : ℕ) (z : ℂ) :
    ((m + n)! : ℂ) * (padeDen m n).eval z =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (m + n - k)! * (-z) ^ k := by
  rw [padeDen_eq_padeNum_comp_neg_X, eval_comp, eval_neg, eval_X, add_comm m n,
    factorial_mul_eval_padeNum]

/-- The scaled numerator is the value at `0` of the sum of the derivatives of `Xⁿ (X + z)ᵐ`. -/
private theorem factorial_mul_eval_padeNum_eq_sumIDeriv (m n : ℕ) (z : ℂ) :
    ((m + n)! : ℂ) * (padeNum m n).eval z =
      (sumIDeriv (X ^ n * (X + C z) ^ m)).eval 0 := by
  have hP : (X ^ n * (X + C z) ^ m : ℂ[X]) =
      ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℂ) * z ^ k) • X ^ (m + n - k) := by
    rw [add_comm X, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [show m + n - k = n + (m - k) by omega, smul_eq_C_mul, pow_add, map_mul, map_pow,
      map_natCast]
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
    push_cast
    ring_nf
  simp only [hQ, Complex.real_smul, eval_mul, eval_pow, eval_sub, eval_X, eval_C, hu, he,
    mul_pow ((1 - u : ℝ) : ℂ)]
  push_cast
  ring

/-- **Perron's integrals and the exact remainder** for the `[m/n]` Padé approximant `p / q` of
the exponential: `(m + n)! p(z)` and `(m + n)! q(z)` are the integrals over `(0, ∞)` of
`tⁿ (t + z)ᵐ e⁻ᵗ` and `(t - z)ⁿ tᵐ e⁻ᵗ`, and `(m + n)! (eᶻ q(z) - p(z))` is
`(-1)ⁿ z^(m + n + 1) ∫₀¹ uⁿ (1 - u)ᵐ e^(u z) du`. -/
theorem pade_integral_and_remainder (m n : ℕ) (z : ℂ) :
    ((m + n)! : ℂ) * (padeNum m n).eval z =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * ((t : ℂ) + z) ^ m * (Real.exp (-t) : ℂ) ∧
    ((m + n)! : ℂ) * (padeDen m n).eval z =
      ∫ t in Ioi (0 : ℝ), ((t : ℂ) - z) ^ n * (t : ℂ) ^ m * (Real.exp (-t) : ℂ) ∧
    ((m + n)! : ℂ) * (Complex.exp z * (padeDen m n).eval z - (padeNum m n).eval z) =
      (-1) ^ n * z ^ (m + n + 1) *
        ∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * Complex.exp (u * z) :=
  ⟨factorial_mul_eval_padeNum_eq_integral m n z, factorial_mul_eval_padeDen_eq_integral m n z,
    factorial_mul_exp_mul_eval_padeDen_sub_eval_padeNum m n z⟩

end TauCeti
