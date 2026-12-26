/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
import TauCeti.Analysis.Polynomial.Exp.Integral
import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Integral

/-!
# Padé approximants of `e^{-x}` on the half-line

Let `p = padeNum m n` and `q = padeDen m n` be the numerator and the denominator of the `[m/n]`
Padé approximant of `eᶻ`. On the negative real axis `z = -x`, `x ≥ 0`, the denominator is real and
positive, so `p(-x) / q(-x)` approximates `e^{-x}` on the half-line `[0, ∞)` without poles.

For the `[m/3m]` approximants the error is at most `3^{-3m}` uniformly on `[0, ∞)`: by Perron's
integrals, `(4m)! q(-x) = ∫₀^∞ (t(t + x)³)ᵐ e⁻ᵗ dt`, and the error times `(4m)! q(-x)` is, up to
sign, `∫₀^x (t³(x - t))ᵐ e⁻ᵗ dt`; the identity
`t(x + t)³ = 27 t³ (x - t) + t(x + 7t)(x - 2t)²` compares the two integrands on `[0, x]`.

## Main results

* `TauCeti.eval_neg_ofReal_padeDen_pos`: `q(-x)` is real and positive for `x ≥ 0`.
* `TauCeti.factorial_mul_eval_neg_ofReal_padeDen`: `(m + n)! q(-x)` is the real integral
  `∫₀^∞ (t + x)ⁿ tᵐ e⁻ᵗ dt`.
* `TauCeti.norm_factorial_mul_exp_neg_mul_eval_padeDen_sub_eval_padeNum`: for `x ≥ 0`,
  `‖(m + n)! (e^{-x} q(-x) - p(-x))‖ = x^(m + n + 1) ∫₀¹ uⁿ (1 - u)ᵐ e^{-ux} du`.
* `TauCeti.norm_exp_neg_sub_pade_eq`: the error `‖e^{-x} - p(-x) / q(-x)‖` for `x ≥ 0` as the
  quotient of these two integrals.
* `TauCeti.norm_exp_neg_sub_pade_le`: for `x ≥ 0` the `[m/3m]` approximant has a positive
  denominator at `-x` and `‖e^{-x} - p(-x) / q(-x)‖ ≤ (1 / 3) ^ (3m)`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, (5.19), p. 143, proof p. 144.
-/

public section

open MeasureTheory Polynomial Set
open scoped Nat ComplexOrder

namespace TauCeti

/-- For `x ≥ 0` the denominator `q` of the `[m/n]` Padé approximant of the exponential is real
and positive at `-x`, in the order `ComplexOrder`. -/
theorem eval_neg_ofReal_padeDen_pos (m n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (padeDen m n).eval (-(x : ℂ)) := by
  have h := factorial_mul_eval_padeDen m n (-(x : ℂ))
  have hN : ((m + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  -- the scaled value `(m + n)! q(-x) = ∑ₖ C(n, k) (m + n - k)! xᵏ` has a positive constant term
  have hS : (0 : ℝ) < ((m + n)! : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (m + n - k)! * x ^ k := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one, one_mul]
    positivity
  have hq : (padeDen m n).eval (-(x : ℂ)) = ((((m + n)! : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (m + n - k)! * x ^ k : ℝ) : ℂ) := by
    rw [neg_neg] at h
    push_cast
    rw [← h, inv_mul_cancel_left₀ hN]
  rw [hq]
  exact Complex.zero_lt_real.2 hS

/-- **Perron's integral for the denominator on the negative axis**: for real `x`,
`(m + n)! q(-x) = ∫₀^∞ (t + x)ⁿ tᵐ e⁻ᵗ dt` is real, for the `[m/n]` Padé approximant `p / q` of
the exponential. -/
theorem factorial_mul_eval_neg_ofReal_padeDen (m n : ℕ) (x : ℝ) :
    ((m + n)! : ℂ) * (padeDen m n).eval (-(x : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), (t + x) ^ n * t ^ m * Real.exp (-t) : ℝ) : ℂ) := by
  rw [factorial_mul_eval_padeDen_eq_integral]
  rw [← integral_complex_ofReal]
  congr 1
  ext t
  push_cast
  rw [sub_neg_eq_add]

/-- **The remainder of the Padé approximants on the negative axis**: for `x ≥ 0`,
`‖(m + n)! (e^{-x} q(-x) - p(-x))‖ = x^(m + n + 1) ∫₀¹ uⁿ (1 - u)ᵐ e^{-ux} du` for the `[m/n]`
Padé approximant `p / q` of the exponential. -/
theorem norm_factorial_mul_exp_neg_mul_eval_padeDen_sub_eval_padeNum (m n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    ‖((m + n)! : ℂ) * (Complex.exp (-(x : ℂ)) * (padeDen m n).eval (-(x : ℂ)) -
        (padeNum m n).eval (-(x : ℂ)))‖ =
      x ^ (m + n + 1) * ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) := by
  have hI : 0 ≤ ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) :=
    intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ by
      have : 0 ≤ 1 - u := sub_nonneg.2 hu.2
      have := hu.1
      positivity
  rw [factorial_mul_exp_mul_eval_padeDen_sub_eval_padeNum,
    show ∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * Complex.exp (u * -(x : ℂ)) =
      ((∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) : ℝ) : ℂ) by
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        push_cast
        rw [mul_neg]]
  simp [norm_pow, abs_of_nonneg hx, abs_of_nonneg hI]

/-- **The error of the Padé approximants on the half-line**: for `x ≥ 0` the `[m/n]` Padé
approximant `p / q` of the exponential satisfies
`‖e^{-x} - p(-x) / q(-x)‖ = x^(m + n + 1) ∫₀¹ uⁿ (1 - u)ᵐ e^{-ux} du / ∫₀^∞ (t + x)ⁿ tᵐ e⁻ᵗ dt`. -/
theorem norm_exp_neg_sub_pade_eq (m n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖(Real.exp (-x) : ℂ) - (padeNum m n).eval (-(x : ℂ)) / (padeDen m n).eval (-(x : ℂ))‖ =
      x ^ (m + n + 1) * (∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x))) /
        ∫ t in Ioi (0 : ℝ), (t + x) ^ n * t ^ m * Real.exp (-t) := by
  have hN : ((m + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hq := (eval_neg_ofReal_padeDen_pos m n hx).ne'
  have hD := factorial_mul_eval_neg_ofReal_padeDen m n x
  have hD0 : 0 ≤ ∫ t in Ioi (0 : ℝ), (t + x) ^ n * t ^ m * Real.exp (-t) :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity
  rw [← norm_factorial_mul_exp_neg_mul_eval_padeDen_sub_eval_padeNum m n hx,
    ← Real.norm_of_nonneg hD0, ← Complex.norm_real, ← hD, ← norm_div, mul_div_mul_left _ _ hN]
  congr 1
  rw [sub_div, mul_div_cancel_right₀ _ hq, Complex.ofReal_exp, Complex.ofReal_neg]

/-- For `0 ≤ u ≤ 1`, `27ᵐ u^(3m) (1 - u)ᵐ ≤ uᵐ (u + 1)^(3m)`. -/
private theorem twenty_seven_pow_mul_pow_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    27 ^ m * (u ^ (3 * m) * (1 - u) ^ m) ≤ u ^ m * (u + 1) ^ (3 * m) := by
  -- `u (u + 1)³ - 27 u³ (1 - u) = u (1 + 7u) (1 - 2u)²`
  have hpoly : 27 * (u ^ 3 * (1 - u)) ≤ u * (u + 1) ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hu.1 (by linarith [hu.1] : 0 ≤ 1 + 7 * u))
      (sq_nonneg (1 - 2 * u))]
  have h := pow_le_pow_left₀
    (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hu.1 3) (sub_nonneg.2 hu.2))) hpoly m
  rwa [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h

/-- For `x ≥ 0`, `3^(3m) x^(4m + 1) ∫₀¹ u^(3m) (1 - u)ᵐ e^{-ux} du` is at most
`∫₀^∞ (t + x)^(3m) tᵐ e⁻ᵗ dt`. -/
private theorem three_pow_mul_remainder_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    3 ^ (3 * m) * (x ^ (m + 3 * m + 1) *
        ∫ u in (0 : ℝ)..1, u ^ (3 * m) * (1 - u) ^ m * Real.exp (-(u * x))) ≤
      ∫ t in Ioi (0 : ℝ), (t + x) ^ (3 * m) * t ^ m * Real.exp (-t) := by
  set f : ℝ → ℝ := fun t ↦ (t + x) ^ (3 * m) * t ^ m * Real.exp (-t) with hf
  have hint : IntegrableOn f (Ioi 0) := by
    refine (integrableOn_eval_mul_exp_neg_Ioi (𝕜 := ℝ) ((X + C x) ^ (3 * m) * X ^ m)).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    simp [hf]
  -- the integral over `(0, ∞)` dominates the integral over `[0, x]`
  have hA : ∫ t in (0 : ℝ)..x, f t ≤ ∫ t in Ioi (0 : ℝ), f t := by
    rw [intervalIntegral.integral_of_le hx]
    refine setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      Ioc_subset_Ioi_self.eventuallySubset
    have : 0 < t := ht
    simp only [hf, Pi.zero_apply]
    positivity
  -- on `[0, x]`, substitute `t = xu`
  have hB : ∫ t in (0 : ℝ)..x, f t = x * ∫ u in (0 : ℝ)..1, f (x * u) := by
    rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one]
  have hC : 3 ^ (3 * m) * x ^ (m + 3 * m) *
      ∫ u in (0 : ℝ)..1, u ^ (3 * m) * (1 - u) ^ m * Real.exp (-(u * x)) ≤
        ∫ u in (0 : ℝ)..1, f (x * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ ?_
    have hfx : f (x * u) = u ^ m * (u + 1) ^ (3 * m) * (x ^ (m + 3 * m) * Real.exp (-(u * x))) := by
      simp only [hf]
      rw [show x * u + x = x * (u + 1) by ring, mul_pow, mul_pow, mul_comm x u]
      ring
    have h27 : (3 : ℝ) ^ (3 * m) = 27 ^ m := by rw [pow_mul]; norm_num
    rw [hfx, h27]
    calc 27 ^ m * x ^ (m + 3 * m) * (u ^ (3 * m) * (1 - u) ^ m * Real.exp (-(u * x))) =
        27 ^ m * (u ^ (3 * m) * (1 - u) ^ m) * (x ^ (m + 3 * m) * Real.exp (-(u * x))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (twenty_seven_pow_mul_pow_le hu m) (by positivity)
  calc _ = x * (3 ^ (3 * m) * x ^ (m + 3 * m) *
        ∫ u in (0 : ℝ)..1, u ^ (3 * m) * (1 - u) ^ m * Real.exp (-(u * x))) := by ring
    _ ≤ x * ∫ u in (0 : ℝ)..1, f (x * u) := mul_le_mul_of_nonneg_left hC hx
    _ ≤ _ := hB ▸ hA

/-- The `[m/3m]` Padé approximant `p / q` of the exponential approximates `e^{-x}` on `[0, ∞)`
with error at most `3^{-3m}`: for `x ≥ 0` the denominator `q(-x)` is real and positive, in the
order `ComplexOrder`, and `‖e^{-x} - p(-x) / q(-x)‖ ≤ (1 / 3) ^ (3m)`. -/
theorem norm_exp_neg_sub_pade_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (padeDen m (3 * m)).eval (-(x : ℂ)) ∧
      ‖(Real.exp (-x) : ℂ) -
          (padeNum m (3 * m)).eval (-(x : ℂ)) / (padeDen m (3 * m)).eval (-(x : ℂ))‖ ≤
        (1 / 3 : ℝ) ^ (3 * m) := by
  have hq := eval_neg_ofReal_padeDen_pos m (3 * m) hx
  refine ⟨hq, ?_⟩
  have hD : 0 < ∫ t in Ioi (0 : ℝ), (t + x) ^ (3 * m) * t ^ m * Real.exp (-t) := by
    have h := mul_pos (by positivity : (0 : ℂ) < ((m + 3 * m)! : ℂ)) hq
    rwa [factorial_mul_eval_neg_ofReal_padeDen, Complex.zero_lt_real] at h
  rw [norm_exp_neg_sub_pade_eq m (3 * m) hx, div_le_iff₀ hD, one_div_pow, div_mul_eq_mul_div,
    one_mul, le_div_iff₀ (by positivity)]
  linarith [three_pow_mul_remainder_le m hx]

end TauCeti
