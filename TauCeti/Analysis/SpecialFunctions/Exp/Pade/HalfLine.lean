/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Integral
public import TauCeti.Analysis.SpecialFunctions.Exp.RationalDecay
import TauCeti.Analysis.Polynomial.Exp.Integral
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.MeasureTheory.Integral.Exp.Decay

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

* `TauCeti.factorial_mul_eval_padeDen_neg_ofReal`: the denominator at `-x` as a real integral.
* `TauCeti.eval_padeDen_neg_ofReal_pos`: the denominator is positive at `-x` for `x ≥ 0`.
* `TauCeti.factorial_mul_exp_neg_mul_eval_padeDen_sub_eval_padeNum_neg_ofReal`: the residual at
  `-x` as a real integral over `[0, x]`.
* `TauCeti.exp_neg_sub_padeNum_div_padeDen_eq`: the error at `-x`, for `x ≥ 0`, as the quotient
  of the two integrals.
* `TauCeti.exists_ratFunc_eval_eq_padeNum_div_padeDen`: on `[0, ∞)` the approximant at `-x` is a
  real rational function of type `(m, n)` without poles.
* `TauCeti.norm_exp_neg_sub_pade_le`: the `(m, 3m)` approximant has a positive denominator and
  error at most `3^(-3m)` on `[0, ∞)`.
* `TauCeti.expDecayError_le_one_third_pow`, `TauCeti.expDecayError_self_le_one_third_pow`:
  `E_{m,3m}(e^{-x}) ≤ 3^(-3m)`, and `E_{nn}(e^{-x}) ≤ 3⁻ⁿ` when `3 ∣ n`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, §5B, (5.18)–(5.19), pp. 143–144.
-/

public section

open MeasureTheory Polynomial Set
open scoped ComplexOrder Nat

namespace TauCeti

/-! ### Perron's integrals on the negative real axis -/

/-- The scaled denominator of the `[m/n]` Padé approximant of `eᶻ` at `-x` is the real integral
`(m + n)! q(-x) = ∫₀^∞ (t + x)ⁿ tᵐ e⁻ᵗ dt`. -/
theorem factorial_mul_eval_padeDen_neg_ofReal (m n : ℕ) (x : ℝ) :
    ((m + n)! : ℂ) * (padeDen m n).eval (-(x : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), (t + x) ^ n * t ^ m * Real.exp (-t) : ℝ) : ℂ) := by
  rw [factorial_mul_eval_padeDen_eq_integral, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  push_cast
  ring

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
  -- the integral over `[0, 1]` is real
  have hreal : (∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * Complex.exp (u * -(x : ℂ))) =
      ((∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    push_cast
    ring_nf
  -- substitute `t = u x` to pass from `[0, 1]` to `[0, x]`
  have hsub : x ^ (m + n + 1) *
      ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) =
        ∫ t in (0 : ℝ)..x, t ^ n * (x - t) ^ m * Real.exp (-t) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have h := intervalIntegral.integral_comp_mul_right
      (fun t : ℝ ↦ t ^ n * (x - t) ^ m * Real.exp (-t)) (a := 0) (b := 1) hx
    rw [zero_mul, one_mul, smul_eq_mul] at h
    have hcongr : (∫ u in (0 : ℝ)..1, (u * x) ^ n * (x - u * x) ^ m * Real.exp (-(u * x))) =
        x ^ (m + n) * ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show x - u * x = x * (1 - u) by ring, mul_pow, mul_pow, pow_add]
      ring
    rw [hcongr] at h
    rw [pow_succ, mul_comm (x ^ (m + n)) x, mul_assoc, h, ← mul_assoc, mul_inv_cancel₀ hx,
      one_mul]
  rw [hreal, ← hsub]
  push_cast
  rw [neg_pow, neg_pow (x : ℂ)]
  have h2 : ((-1 : ℂ) ^ n) * (-1) ^ (m + n + 1) = (-1) ^ (m + 1) := by
    rw [← pow_add, show n + (m + n + 1) = (m + 1) + 2 * n by ring, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  linear_combination (x : ℂ) ^ (m + n + 1) *
    ((∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * Real.exp (-(u * x)) : ℝ) : ℂ) * h2

/-- The integrand `(t + x)ⁿ tᵐ e⁻ᵗ` of the denominator is integrable on `(0, ∞)`. -/
private theorem integrableOn_add_pow_mul_pow_mul_exp_neg (m n : ℕ) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (t + x) ^ n * t ^ m * Real.exp (-t)) (Ioi 0) := by
  refine (integrableOn_eval_mul_exp_neg_Ioi (𝕜 := ℝ) ((X + C x) ^ n * X ^ m)).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  simp

/-- For `x ≥ 0` the denominator integral `∫₀^∞ (t + x)ⁿ tᵐ e⁻ᵗ dt` is positive: it is at least
`(m + n)!`, its value at `x = 0`. -/
private theorem integral_add_pow_mul_pow_mul_exp_neg_pos (m n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < ∫ t in Ioi (0 : ℝ), (t + x) ^ n * t ^ m * Real.exp (-t) := by
  have h := integral_pow_mul_exp_neg_mul_Ioi (m + n) one_pos
  simp only [one_mul, one_pow, div_one] at h
  refine (Nat.cast_pos.2 (Nat.factorial_pos (m + n))).trans_le (h ▸ ?_)
  refine setIntegral_mono_on ?_ (integrableOn_add_pow_mul_pow_mul_exp_neg m n x)
    measurableSet_Ioi fun t ht ↦ ?_
  · simpa using integrableOn_pow_mul_exp_neg_mul_Ioi (m + n) one_pos
  · have ht : 0 ≤ t := le_of_lt ht
    rw [pow_add, mul_comm (t ^ m)]
    gcongr
    linarith

/-- For `x ≥ 0` the denominator of the `[m/n]` Padé approximant of `eᶻ` is real and positive
at `-x`, in the order `ComplexOrder`. -/
theorem eval_padeDen_neg_ofReal_pos (m n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (padeDen m n).eval (-(x : ℂ)) := by
  have hf : (0 : ℂ) < ((m + n)! : ℂ) := by exact_mod_cast Nat.factorial_pos _
  have hpos := Complex.zero_lt_real.2 (integral_add_pow_mul_pow_mul_exp_neg_pos m n hx)
  rw [← factorial_mul_eval_padeDen_neg_ofReal] at hpos
  have heq : (padeDen m n).eval (-(x : ℂ)) =
      ((m + n)! : ℂ)⁻¹ * (((m + n)! : ℂ) * (padeDen m n).eval (-(x : ℂ))) := by
    rw [← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]
  rw [heq]
  exact mul_pos (inv_pos_of_pos hf) hpos

/-- **The error of the Padé approximants of `e^{-x}` on the half-line**: for `x ≥ 0` the error of
the `[m/n]` approximant `p / q` of `eᶻ` at `-x` is
`e⁻ˣ - p(-x) / q(-x) = (-1)^(m + 1) ∫₀^x tⁿ (x - t)ᵐ e⁻ᵗ dt / ∫₀^∞ (t + x)ⁿ tᵐ e⁻ᵗ dt`. -/
theorem exp_neg_sub_padeNum_div_padeDen_eq (m n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (Real.exp (-x) : ℂ) - (padeNum m n).eval (-(x : ℂ)) / (padeDen m n).eval (-(x : ℂ)) =
      (-1) ^ (m + 1) * (((∫ t in (0 : ℝ)..x, t ^ n * (x - t) ^ m * Real.exp (-t)) /
        ∫ t in Ioi (0 : ℝ), (t + x) ^ n * t ^ m * Real.exp (-t) : ℝ) : ℂ) := by
  have hq := (eval_padeDen_neg_ofReal_pos m n hx).ne'
  have hf : ((m + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Complex.ofReal_div, ← factorial_mul_eval_padeDen_neg_ofReal, mul_div_assoc', ←
    factorial_mul_exp_neg_mul_eval_padeDen_sub_eval_padeNum_neg_ofReal]
  field_simp

/-! ### The `(m, 3m)` approximants -/

/-- On `[0, x]` the integrand `t³ᵐ (x - t)ᵐ e⁻ᵗ` of the residual of the `(m, 3m)` Padé
approximant at `-x` is at most `27⁻ᵐ` times the integrand `(t + x)³ᵐ tᵐ e⁻ᵗ` of its denominator,
since `t (x + t)³ - 27 t³ (x - t) = t (x + 7t) (x - 2t)²`. -/
private theorem pow_mul_sub_pow_mul_exp_neg_le {m : ℕ} {x t : ℝ} (ht : t ∈ Icc 0 x) :
    t ^ (3 * m) * (x - t) ^ m * Real.exp (-t) ≤
      (1 / 3 : ℝ) ^ (3 * m) * ((t + x) ^ (3 * m) * t ^ m * Real.exp (-t)) := by
  obtain ⟨ht0, htx⟩ := ht
  have hx : 0 ≤ x := ht0.trans htx
  have hkey : t ^ 3 * (x - t) ≤ (1 / 27) * (t * (t + x) ^ 3) := by
    have hsq : 0 ≤ t * (x + 7 * t) * (x - 2 * t) ^ 2 := by positivity
    nlinarith [hsq]
  have hbase : 0 ≤ t ^ 3 * (x - t) := mul_nonneg (by positivity) (by linarith)
  have hpow := pow_le_pow_left₀ hbase hkey m
  have h27 : (1 / 3 : ℝ) ^ (3 * m) = (1 / 27) ^ m := by
    rw [pow_mul]; norm_num
  rw [h27, pow_mul, pow_mul, ← mul_pow, ← mul_assoc, ← mul_assoc]
  gcongr
  calc (t ^ 3 * (x - t)) ^ m ≤ ((1 / 27) * (t * (t + x) ^ 3)) ^ m := hpow
    _ = (1 / 27) ^ m * ((t + x) ^ 3) ^ m * t ^ m := by rw [mul_pow, mul_pow]; ring

/-- **The `(m, 3m)` Padé approximants of `e^{-x}`**: for `x ≥ 0` the denominator of the
`[m/3m]` Padé approximant `p / q` of `eᶻ` is real and positive at `-x` (in the order
`ComplexOrder`), and `|e⁻ˣ - p(-x) / q(-x)| ≤ 3^(-3m)`. -/
theorem norm_exp_neg_sub_pade_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (padeDen m (3 * m)).eval (-(x : ℂ)) ∧
      ‖(Real.exp (-x) : ℂ) -
          (padeNum m (3 * m)).eval (-(x : ℂ)) / (padeDen m (3 * m)).eval (-(x : ℂ))‖ ≤
        (1 / 3 : ℝ) ^ (3 * m) := by
  refine ⟨eval_padeDen_neg_ofReal_pos m (3 * m) hx, ?_⟩
  set D := ∫ t in Ioi (0 : ℝ), (t + x) ^ (3 * m) * t ^ m * Real.exp (-t) with hD
  have hDpos : 0 < D := integral_add_pow_mul_pow_mul_exp_neg_pos m (3 * m) hx
  rw [exp_neg_sub_padeNum_div_padeDen_eq m (3 * m) hx, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hDpos,
    div_le_iff₀ hDpos]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t + x) ^ (3 * m) * t ^ m * Real.exp (-t))
      volume 0 x := by
    apply Continuous.intervalIntegrable
    fun_prop
  -- the residual integral is nonnegative and at most `27⁻ᵐ` times the integral over `[0, x]`
  have hnum : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ (3 * m) * (x - t) ^ m * Real.exp (-t) :=
    intervalIntegral.integral_nonneg hx fun t ht ↦
      mul_nonneg (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (by linarith [ht.2]) _))
        (Real.exp_pos _).le
  rw [abs_of_nonneg hnum]
  calc (∫ t in (0 : ℝ)..x, t ^ (3 * m) * (x - t) ^ m * Real.exp (-t))
      ≤ ∫ t in (0 : ℝ)..x,
          (1 / 3 : ℝ) ^ (3 * m) * ((t + x) ^ (3 * m) * t ^ m * Real.exp (-t)) := by
        refine intervalIntegral.integral_mono_on hx ?_ (hint.const_mul _) fun t ht ↦
          pow_mul_sub_pow_mul_exp_neg_le ht
        apply Continuous.intervalIntegrable
        fun_prop
    _ = (1 / 3 : ℝ) ^ (3 * m) *
          ∫ t in (0 : ℝ)..x, (t + x) ^ (3 * m) * t ^ m * Real.exp (-t) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (1 / 3 : ℝ) ^ (3 * m) * D := by
        gcongr
        -- the integral over `(0, x]` is at most the integral over `(0, ∞)`
        rw [intervalIntegral.integral_of_le hx, hD]
        refine setIntegral_mono_set (integrableOn_add_pow_mul_pow_mul_exp_neg m (3 * m) x) ?_
          (ae_of_all _ Ioc_subset_Ioi_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [mem_Ioi.1 ht]) _)
          (pow_nonneg (le_of_lt ht) _)) (Real.exp_pos _).le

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
  have hQ0 : Q ≠ 0 := fun h ↦ hQne le_rfl (by rw [h, eval_zero])
  have hdeg {N : ℕ} (c : ℕ → ℝ) :
      (∑ k ∈ Finset.range (N + 1), C (c k) * X ^ k).natDegree ≤ N :=
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  set r := algebraMap ℝ[X] (RatFunc ℝ) P / algebraMap ℝ[X] (RatFunc ℝ) Q
  -- `r` is `P / Q` up to the common factor of `P` and `Q`, so it has the same values
  have hr {x : ℝ} (hx : 0 ≤ x) : r.denom.eval x ≠ 0 ∧ r.num.eval x / r.denom.eval x =
      P.eval x / Q.eval x := by
    obtain ⟨c, hPc, hQc⟩ := RatFunc.exists_eq_mul_num_and_eq_mul_denom hQ0 (z := r) rfl
    have h := hQne hx
    rw [hQc, eval_mul] at h
    rw [hPc, hQc, eval_mul, eval_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul h)]
    exact ⟨right_ne_zero_of_mul h, rfl⟩
  refine ⟨r, ?_, (natDegree_le_of_dvd (RatFunc.denom_div_dvd P Q) hQ0).trans (hdeg _),
    fun x hx ↦ ⟨(hr hx).1, ?_⟩⟩
  · by_cases hP0 : P = 0
    · simp [r, hP0]
    · exact (natDegree_le_of_dvd (RatFunc.num_div_dvd P hQ0) hP0).trans (hdeg _)
  · rw [(hr hx).2, Complex.ofReal_div, hPx, hQx, mul_div_mul_left _ _ hf]

/-- The error `E_{m,3m}(e^{-x})` of best rational approximation of type `(m, 3m)` of `e^{-x}` on
`[0, ∞)` is at most `3^(-3m)`. -/
theorem expDecayError_le_one_third_pow (m : ℕ) :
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
  exact (expDecayError_anti (by omega) le_rfl).trans (expDecayError_le_one_third_pow m)

end TauCeti
