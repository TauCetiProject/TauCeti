/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Integral
public import TauCeti.Analysis.SpecialFunctions.Exp.RationalDecay.Basic
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Analysis.Approximation.Rational.Basic
import TauCeti.Analysis.Polynomial.Exp.Integral
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Padé approximants of `e^{-x}` on the half-line

Let `p / q` be the `[m/n]` Padé approximant of `eᶻ`. At `z = -x` with `x ≥ 0` Perron's integrals
become integrals of nonnegative real functions:

* `(m + n)! q(-x) = ∫₀^∞ (t + x)ⁿ tᵐ e⁻ᵗ dt`, which is positive,
* `(m + n)! (e⁻ˣ q(-x) - p(-x)) = (-1)^(m + 1) ∫₀^x tⁿ (x - t)ᵐ e⁻ᵗ dt`,

so the error `e⁻ˣ - p(-x) / q(-x)` is, up to the sign `(-1)^(m + 1)`, the quotient of these two
integrals. For `n = 3m` the polynomial identity
`t (x + t)³ = 27 t³ (x - t) + t (x + 7t) (x - 2t)²` bounds the integrand of the numerator by
`27⁻ᵐ` times that of the denominator on `[0, x]`, so the `(m, 3m)` approximant of `e^{-x}` has
error at most `3^(-3m)` on the whole half-line `[0, ∞)`. In particular the error
`E_{nn}(e^{-x})` of best rational approximation of type `(n, n)` on `[0, ∞)` is at most `3⁻ⁿ`
whenever `3` divides `n`.

## Main results

* `TauCeti.three_pow_mul_integral_pow_mul_sub_pow_mul_exp_neg_le_integral_Ioi` compares the
  residual and denominator integrals for the `(m, 3m)` approximant.
* `TauCeti.exists_ratFunc_eval_eq_padeNum_div_padeDen`: on `[0, ∞)` the approximant at `-x` is a
  real rational function of type `(m, n)` without poles.
* `TauCeti.norm_exp_neg_sub_pade_le`: the `(m, 3m)` approximant has a positive denominator and
  error at most `3^(-3m)` on `[0, ∞)`.
* `TauCeti.expDecayError_three_mul_le_one_third_pow`,
  `TauCeti.expDecayError_self_le_one_third_pow`: `E_{m,3m}(e^{-x}) ≤ 3^(-3m)`, and
  `E_{nn}(e^{-x}) ≤ 3⁻ⁿ` when `3 ∣ n`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, §5B, (5.18)–(5.19), pp. 143–144.
-/

public section

open MeasureTheory Polynomial Set
open scoped ComplexOrder Nat

namespace TauCeti

/-! ### The `(m, 3m)` approximants -/

/-- For `x ≥ 0`, the residual integral of the `(m, 3m)` Padé approximant at `-x` is at most
`3^(-3m)` times its denominator integral (Braess, (5.19), proof on p. 144). -/
theorem three_pow_mul_integral_pow_mul_sub_pow_mul_exp_neg_le_integral_Ioi
    (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    3 ^ (3 * m) * (∫ t in (0 : ℝ)..x, t ^ (3 * m) * (x - t) ^ m * Real.exp (-t)) ≤
      ∫ t in Ioi (0 : ℝ), (t + x) ^ (3 * m) * t ^ m * Real.exp (-t) := by
  set f : ℝ → ℝ := fun t ↦ (t + x) ^ (3 * m) * t ^ m * Real.exp (-t) with hf
  have hint : IntegrableOn f (Ioi 0) := by
    refine (integrableOn_eval_mul_exp_neg_Ioi (𝕜 := ℝ) ((X + C x) ^ (3 * m) * X ^ m)).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    simp [hf]
  -- the integral over `(0, ∞)` dominates the integral over `[0, x]`
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ f t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      have := mem_Ioi.mp ht
      simp only [hf]
      positivity
  refine le_trans ?_ (hint.intervalIntegral_le_integral_Ioi hnonneg hx)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hx
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
  obtain ⟨ht₀, htx⟩ := mem_Icc.mp ht
  have hv := sub_nonneg.mpr htx
  have hc := twenty_seven_mul_sq_mul_le_two_mul_add_cube ht₀ hv
  rw [show 2 * t + (x - t) = t + x by ring] at hc
  have hpoly : 27 * (t ^ 3 * (x - t)) ≤ (t + x) ^ 3 * t := by
    convert mul_le_mul_of_nonneg_right hc ht₀ using 1
    ring
  have hpow := pow_le_pow_left₀
    (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg ht₀ 3) hv)) hpoly m
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hpow
  have h27 : (3 : ℝ) ^ (3 * m) = 27 ^ m := by rw [pow_mul]; norm_num
  rw [h27, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

/-- **The `(m, 3m)` Padé approximants of `e^{-x}`**: for `x ≥ 0` the denominator of the
`[m/3m]` Padé approximant `p / q` of `eᶻ` is real and positive at `-x` (in the order
`ComplexOrder`), and `|e⁻ˣ - p(-x) / q(-x)| ≤ 3^(-3m)`. -/
theorem norm_exp_neg_sub_pade_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (padeDen m (3 * m)).eval (-(x : ℂ)) ∧
      ‖(Real.exp (-x) : ℂ) -
          (padeNum m (3 * m)).eval (-(x : ℂ)) / (padeDen m (3 * m)).eval (-(x : ℂ))‖ ≤
        (1 / 3 : ℝ) ^ (3 * m) := by
  have hq := eval_padeDen_neg_ofReal_pos m (3 * m) hx
  refine ⟨hq, ?_⟩
  have hD : 0 < ∫ t in Ioi (0 : ℝ), (t + x) ^ (3 * m) * t ^ m * Real.exp (-t) := by
    have h := mul_pos (by positivity : (0 : ℂ) < ((m + 3 * m)! : ℂ)) hq
    rwa [factorial_mul_eval_padeDen_neg_ofReal, Complex.zero_lt_real] at h
  have hnum : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ (3 * m) * (x - t) ^ m * Real.exp (-t) := by
    refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
    obtain ⟨ht₀, htx⟩ := mem_Icc.mp ht
    have := sub_nonneg.mpr htx
    positivity
  rw [exp_neg_sub_padeNum_div_padeDen_eq m (3 * m) hq.ne', norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_div, abs_of_nonneg hnum, abs_of_pos hD]
  rw [one_div_pow, div_le_div_iff₀ hD (by positivity), one_mul, mul_comm]
  exact three_pow_mul_integral_pow_mul_sub_pow_mul_exp_neg_le_integral_Ioi m hx

/-! ### The error of best approximation -/

/-- On the half-line `[0, ∞)` the `[m/n]` Padé approximant `p / q` of `eᶻ`, taken at `-x`, is a
real rational function of type `(m, n)`: there is `r : RatFunc ℝ` whose normalized numerator and
denominator have degrees at most `m` and `n`, whose denominator has no zero on `[0, ∞)`, and with
`r(x) = p(-x) / q(-x)` for `x ≥ 0`. -/
theorem exists_ratFunc_eval_eq_padeNum_div_padeDen (m n : ℕ) :
    ∃ r : RatFunc ℝ, r.num.natDegree ≤ m ∧ r.denom.natDegree ≤ n ∧
      ∀ x : ℝ, 0 ≤ x → r.denom.eval x ≠ 0 ∧ ((r.num.eval x / r.denom.eval x : ℝ) : ℂ) =
        (padeNum m n).eval (-(x : ℂ)) / (padeDen m n).eval (-(x : ℂ)) := by
  -- the real polynomials `P(x) = (m + n)! p(-x)` and `Q(x) = (m + n)! q(-x)`
  set P : ℝ[X] := ∑ k ∈ Finset.range (m + 1),
    C ((m.choose k : ℝ) * (m + n - k)! * (-1) ^ k) * X ^ k with hP
  set Q : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
    C ((n.choose k : ℝ) * (m + n - k)!) * X ^ k with hQ
  have hPx (x : ℝ) : ((P.eval x : ℝ) : ℂ) = ((m + n)! : ℂ) * (padeNum m n).eval (-(x : ℂ)) := by
    rw [factorial_mul_eval_padeNum, hP, eval_finsetSum]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    push_cast
    rw [neg_pow (x : ℂ)]
    ring
  have hQx (x : ℝ) : ((Q.eval x : ℝ) : ℂ) = ((m + n)! : ℂ) * (padeDen m n).eval (-(x : ℂ)) := by
    rw [factorial_mul_eval_padeDen, hQ, eval_finsetSum]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, neg_neg]
    push_cast
    ring
  have hf : ((m + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hQne {x : ℝ} (hx : 0 ≤ x) : Q.eval x ≠ 0 := by
    have h := hQx x
    exact_mod_cast h ▸ mul_ne_zero hf (eval_padeDen_neg_ofReal_pos m n hx).ne'
  have hdeg {N : ℕ} (c : ℕ → ℝ) :
      (∑ k ∈ Finset.range (N + 1), C (c k) * X ^ k).natDegree ≤ N :=
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  -- `P / Q` is of type `(m, n)` without poles on every interval `[0, x]`
  have hr (x : ℝ) : IsRationalOn 0 x m n
      (algebraMap ℝ[X] (RatFunc ℝ) P / algebraMap ℝ[X] (RatFunc ℝ) Q) :=
    isRationalOn_div (hdeg _) (hdeg _) fun y hy ↦ hQne hy.1
  simp only [isRationalOn_iff] at hr
  refine ⟨_, (hr 0).1, (hr 0).2.1, fun x hx ↦ ⟨(hr x).2.2 x (right_mem_Icc.2 hx), ?_⟩⟩
  rw [← RatFunc.eval_id_eq_div, RingHom.eval_algebraMap_div_algebraMap _
    (by simpa using hQne hx), eval₂_id, eval₂_id, Complex.ofReal_div, hPx, hQx,
    mul_div_mul_left _ _ hf]

/-- The error `E_{m,3m}(e^{-x})` of best rational approximation of type `(m, 3m)` of `e^{-x}` on
`[0, ∞)` is at most `3^(-3m)`. -/
theorem expDecayError_three_mul_le_one_third_pow (m : ℕ) :
    expDecayError m (3 * m) ≤ (1 / 3 : ℝ) ^ (3 * m) := by
  obtain ⟨r, hm, hn, hr⟩ := exists_ratFunc_eval_eq_padeNum_div_padeDen m (3 * m)
  refine expDecayError_le hm hn fun x hx ↦ ?_
  have h := (norm_exp_neg_sub_pade_le m hx).2
  rw [← (hr x hx).2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- The error `E_{nn}(e^{-x})` of best rational approximation of type `(n, n)` of `e^{-x}` on
`[0, ∞)` is at most `3⁻ⁿ` whenever `3` divides `n`. -/
theorem expDecayError_self_le_one_third_pow {n : ℕ} (hn : 3 ∣ n) :
    expDecayError n n ≤ (1 / 3 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := hn
  exact (expDecayError_anti (by omega) le_rfl).trans (expDecayError_three_mul_le_one_third_pow m)

end TauCeti
