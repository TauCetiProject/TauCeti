/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Interval
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.OneAddDivOneSub
import TauCeti.MeasureTheory.Measure.PolynomialZeroLocus

/-!
# The quotient `p(-x) / p(x)` of a polynomial and its reflection

A polynomial `p` of degree at most `n` cannot make `p(-x) / p(x)` very small on a whole interval
`[δ, 1]` with `0 < δ < 1`. The precise statement is a lower bound for the logarithmic mean of the
quotient: for `p ≠ 0` and `n ≥ 1`, the integral of `log |p(-t) / p(t)|` against `dt / t` over any
compact interval `[a, b]` with `0 < a ≤ b` is greater than `-n π² / 2`. Each zero of `p` contributes
more than `-π² / 2`, because a zero `ξ` is no better than the real zero `-|Re ξ|`, and the
contribution of that zero is, after scaling, minus a part of the integral of
`log |(1 + t) / (1 - t)| / t` over the half-line.

It follows that `|x ^ k * p(-x) / p(x)|` exceeds `exp (-π √(n / k)) ^ k` somewhere on
`[exp (-π √(n / k)), 1]`. The case `k = 1` is Braess's lemma. Rational approximations of `|x|` lead
to quotients of this kind, and the lemma bounds their errors from below.

## Main statements

* `TauCeti.intervalIntegrable_log_norm_eval_sub_div`: the logarithm of `‖p(-t) / p(t)‖` is
  integrable against `dt / t` on `[a, b]` for `0 < a ≤ b`.
* `TauCeti.neg_mul_pi_sq_div_two_lt_integral_log_norm_eval`: the bound for the logarithmic mean of
  `p(-t) / p(t)`, for complex polynomials.
* `TauCeti.exists_exp_neg_pi_sqrt_div_pow_lt_abs`: a large value of `x ^ k * p(-x) / p(x)`.
* `TauCeti.exists_exp_neg_pi_sqrt_lt_abs`: **Braess's lemma**, the case `k = 1`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer, 1986, Chapter V, §5E, Lemma 5.6,
  pp. 153–154.
-/

public section

open MeasureTheory Polynomial Real Set

namespace TauCeti

/-! ### The contribution of one zero -/

/-- For `t > 0` the quotient `‖t + ξ‖ / ‖t - ξ‖` is at least the one for `ξ` replaced by
`-|Re ξ|`. -/
private theorem neg_log_le_log_norm_sub_log_norm {t : ℝ} (ht : 0 < t) {ξ : ℂ} (hξ : t ≠ |ξ.re|) :
    -log ((t + |ξ.re|) / (t - |ξ.re|)) ≤ log ‖(t : ℂ) + ξ‖ - log ‖(t : ℂ) - ξ‖ := by
  have hu : 0 ≤ |ξ.re| := abs_nonneg _
  have hsub : t - |ξ.re| ≠ 0 := sub_ne_zero.2 hξ
  have hadd : 0 < t + |ξ.re| := by linarith
  have h1 : (t : ℂ) + ξ ≠ 0 := fun h ↦ hξ <| by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    rw [show ξ.re = -t by linarith, abs_neg, abs_of_pos ht]
  have h2 : (t : ℂ) - ξ ≠ 0 := fun h ↦ hξ <| by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
    rw [show ξ.re = t by linarith, abs_of_pos ht]
  have key : ‖(t : ℂ) - ξ‖ * |(t - |ξ.re|)| ≤ ‖(t : ℂ) + ξ‖ * (t + |ξ.re|) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    simp only [mul_pow, sq_abs, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    rcases abs_cases ξ.re with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · nlinarith [mul_nonneg (mul_nonneg ht.le h') (sq_nonneg ξ.im),
        mul_nonneg (mul_nonneg ht.le h') (sq_nonneg t),
        mul_nonneg (mul_nonneg ht.le h') (sq_nonneg ξ.re)]
    · nlinarith [mul_nonneg (mul_nonneg ht.le (neg_pos.2 h').le) (sq_nonneg ξ.im)]
  have hlog := log_le_log (by positivity) key
  rw [log_mul (norm_ne_zero_iff.2 h2) (abs_ne_zero.2 hsub),
    log_mul (norm_ne_zero_iff.2 h1) hadd.ne', log_abs] at hlog
  rw [log_div hadd.ne' hsub]
  linarith

/-! ### The logarithmic mean of the quotient -/

section Integral

variable {a b : ℝ} {p q : ℂ[X]}

private theorem ae_eval_ne_zero_and_eval_neg_ne_zero (hp : p ≠ 0) :
    ∀ᵐ t : ℝ, p.eval (t : ℂ) ≠ 0 ∧ p.eval (-t : ℂ) ≠ 0 :=
  (ae_eval_ne_zero hp Complex.ofReal_injective).and
    (ae_eval_ne_zero hp (neg_injective.comp Complex.ofReal_injective))

/-- For a complex polynomial `p`, the function `log ‖p(-t) / p(t)‖ / t`, written as a difference of
logarithms, is integrable on `[a, b]` for `0 < a ≤ b`. -/
theorem intervalIntegrable_log_norm_eval_sub_div (ha : 0 < a) (hab : a ≤ b) (p : ℂ[X]) :
    IntervalIntegrable
      (fun t : ℝ ↦ (log ‖p.eval (-t : ℂ)‖ - log ‖p.eval (t : ℂ)‖) / t) volume a b := by
  have h1 (t : ℝ) : AnalyticAt ℝ (fun t : ℝ ↦ (t : ℂ)) t := Complex.ofRealCLM.analyticAt t
  have h2 : MeromorphicOn (fun t : ℝ ↦ p.eval (t : ℂ)) (uIcc a b) := fun t _ ↦ by
    simpa only [coe_aeval_eq_eval] using ((h1 t).aeval_polynomial p).meromorphicAt
  have h3 : MeromorphicOn (fun t : ℝ ↦ p.eval (-t : ℂ)) (uIcc a b) := fun t _ ↦ by
    simpa only [coe_aeval_eq_eval, Pi.neg_apply] using
      ((h1 t).neg.aeval_polynomial p).meromorphicAt
  simp only [div_eq_mul_inv]
  refine (h3.intervalIntegrable_log_norm.sub h2.intervalIntegrable_log_norm).mul_continuousOn
    (continuousOn_inv₀.mono fun t ht ↦ ?_)
  rw [uIcc_of_le hab] at ht
  exact (ha.trans_le ht.1).ne'

private theorem integral_log_norm_eval_mul (ha : 0 < a) (hab : a ≤ b) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∫ t in a..b, (log ‖(p * q).eval (-t : ℂ)‖ - log ‖(p * q).eval (t : ℂ)‖) / t =
      (∫ t in a..b, (log ‖p.eval (-t : ℂ)‖ - log ‖p.eval (t : ℂ)‖) / t) +
        ∫ t in a..b, (log ‖q.eval (-t : ℂ)‖ - log ‖q.eval (t : ℂ)‖) / t := by
  rw [← intervalIntegral.integral_add (intervalIntegrable_log_norm_eval_sub_div ha hab p)
    (intervalIntegrable_log_norm_eval_sub_div ha hab q)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_eval_ne_zero_and_eval_neg_ne_zero hp,
    ae_eval_ne_zero_and_eval_neg_ne_zero hq] with t hpt hqt _
  simp only [eval_mul, norm_mul]
  rw [log_mul (norm_ne_zero_iff.2 hpt.1) (norm_ne_zero_iff.2 hqt.1),
    log_mul (norm_ne_zero_iff.2 hpt.2) (norm_ne_zero_iff.2 hqt.2)]
  ring

/-- One zero contributes more than `-π² / 2`. -/
private theorem neg_pi_sq_div_two_lt_integral_X_sub_C (ha : 0 < a) (hab : a ≤ b) (ξ : ℂ) :
    -(π ^ 2 / 2) <
      ∫ t in a..b, (log ‖(X - C ξ).eval (-t : ℂ)‖ - log ‖(X - C ξ).eval (t : ℂ)‖) / t := by
  refine (neg_lt_neg (integral_log_add_div_sub_div_lt ha hab |ξ.re|)).trans_le ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_mono_ae_restrict hab
    (integrable_log_add_div_sub_div |ξ.re|).intervalIntegrable.neg
    (intervalIntegrable_log_norm_eval_sub_div ha hab _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume |ξ.re|)] with t ht hne
  have ht0 : 0 < t := ha.trans_le ht.1
  have hneg : ‖(X - C ξ).eval (-t : ℂ)‖ = ‖(t : ℂ) + ξ‖ := by
    rw [eval_sub, eval_X, eval_C, ← norm_neg]
    congr 1
    ring
  rw [hneg, eval_sub, eval_X, eval_C, ← neg_div]
  exact div_le_div_of_nonneg_right (neg_log_le_log_norm_sub_log_norm ht0 hne) ht0.le

private theorem integral_log_norm_eval_multiset_prod (ha : 0 < a) (hab : a ≤ b)
    (s : Multiset ℂ) :
    ∫ t in a..b, (log ‖(s.map fun ξ ↦ X - C ξ).prod.eval (-t : ℂ)‖ -
        log ‖(s.map fun ξ ↦ X - C ξ).prod.eval (t : ℂ)‖) / t =
      (s.map fun ξ ↦ ∫ t in a..b,
        (log ‖(X - C ξ).eval (-t : ℂ)‖ - log ‖(X - C ξ).eval (t : ℂ)‖) / t).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons ξ s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [integral_log_norm_eval_mul ha hab (X_sub_C_ne_zero ξ)
      (monic_multiset_prod_of_monic _ _ fun ξ _ ↦ monic_X_sub_C ξ).ne_zero, ih]

/-- **The logarithmic mean of `p(-t) / p(t)`.** For a nonzero complex polynomial `p` of degree at
most `n`, where `n ≥ 1`, the integral of `log ‖p(-t) / p(t)‖` against `dt / t` over an interval
`[a, b]` with `0 < a ≤ b` is greater than `-n π² / 2`. -/
theorem neg_mul_pi_sq_div_two_lt_integral_log_norm_eval (ha : 0 < a) (hab : a ≤ b) (hp : p ≠ 0)
    {n : ℕ} (hn : n ≠ 0) (hdeg : p.natDegree ≤ n) :
    -(n * (π ^ 2 / 2)) <
      ∫ t in a..b, (log ‖p.eval (-t : ℂ)‖ - log ‖p.eval (t : ℂ)‖) / t := by
  have hsplit := IsAlgClosed.splits p
  have hlead : C p.leadingCoeff ≠ 0 := by simpa using hp
  have hcard : p.roots.card ≤ n := (card_roots' p).trans hdeg
  rw [hsplit.eq_prod_roots, integral_log_norm_eval_mul ha hab hlead
    (monic_multiset_prod_of_monic _ _ fun ξ _ ↦ monic_X_sub_C ξ).ne_zero,
    integral_log_norm_eval_multiset_prod ha hab]
  simp only [eval_C, sub_self, zero_div, intervalIntegral.integral_zero, zero_add]
  rcases eq_or_ne p.roots 0 with h0 | h0
  · simp only [h0, Multiset.map_zero, Multiset.sum_zero, neg_neg_iff_pos]
    positivity
  · calc -(n * (π ^ 2 / 2)) ≤ -(p.roots.card * (π ^ 2 / 2)) := by gcongr
      _ = (p.roots.map fun _ ↦ -(π ^ 2 / 2)).sum := by simp
      _ < _ := Multiset.sum_lt_sum_of_nonempty h0
        fun ξ _ ↦ neg_pi_sq_div_two_lt_integral_X_sub_C ha hab ξ

end Integral

/-! ### Large values of the quotient -/

/-- If `|t ^ k * p(-t) / p(t)| ≤ exp (-L) ^ k` for all `t ∈ [exp (-L), 1]` with `p(t) ≠ 0`, then the
logarithmic mean of `p(-t) / p(t)` over `[exp (-L), 1]` is at most `-k L² / 2`. -/
private theorem integral_log_norm_eval_le_of_abs_le {k : ℕ} {L : ℝ} (hL : 0 ≤ L) {p : ℝ[X]}
    (hp : p ≠ 0) (h : ∀ t ∈ Icc (exp (-L)) 1, p.eval t ≠ 0 →
      |t ^ k * p.eval (-t) / p.eval t| ≤ exp (-L) ^ k) :
    ∫ t in exp (-L)..1, (log ‖(p.map Complex.ofRealHom).eval (-t : ℂ)‖ -
        log ‖(p.map Complex.ofRealHom).eval (t : ℂ)‖) / t ≤ -(k * L ^ 2 / 2) := by
  have hδ : 0 < exp (-L) := exp_pos _
  have hδ1 : exp (-L) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hL)
  have heval (t : ℝ) : ‖(p.map Complex.ofRealHom).eval (t : ℂ)‖ = |p.eval t| := by
    rw [← Complex.ofRealHom_eq_coe, eval_map_apply, Complex.ofRealHom_eq_coe, Complex.norm_real,
      norm_eq_abs]
  have hne : ∀ᵐ t : ℝ, p.eval t ≠ 0 := ae_eval_ne_zero hp Function.injective_id
  have hne' : ∀ᵐ t : ℝ, p.eval (-t) ≠ 0 := ae_eval_ne_zero hp neg_injective
  have h0 : (0 : ℝ) ∉ uIcc (exp (-L)) 1 := by
    rw [uIcc_of_le hδ1]
    exact fun h ↦ hδ.not_ge h.1
  have hne0 (t : ℝ) (ht : t ∈ uIcc (exp (-L)) 1) : t ≠ 0 := fun h ↦ h0 (h ▸ ht)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ -(k * L) * (1 / t)) volume (exp (-L)) 1 :=
    (intervalIntegral.intervalIntegrable_one_div hne0 continuousOn_id).const_mul _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ k * (log t / t)) volume (exp (-L)) 1 :=
    (ContinuousOn.intervalIntegrable fun t ht ↦ ((continuousAt_log (hne0 t ht)).div
      continuousAt_id (hne0 t ht)).continuousWithinAt).const_mul _
  have hval1 : ∫ t in exp (-L)..1, 1 / t = L := by
    rw [integral_one_div h0, one_div, log_inv, log_exp, neg_neg]
  have hval2 : ∫ t in exp (-L)..1, log t / t = -(L ^ 2 / 2) := by
    have h := integral_log_pow_div_self 1 h0
    simp only [pow_one, log_one, log_exp] at h
    rw [h]
    push_cast
    ring
  calc _ ≤ ∫ t in exp (-L)..1, (-(k * L) * (1 / t) - k * (log t / t)) := by
        refine intervalIntegral.integral_mono_ae_restrict hδ1
          (intervalIntegrable_log_norm_eval_sub_div hδ hδ1 _) (hint1.sub hint2) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne,
          ae_restrict_of_ae hne'] with t ht hpt hpt'
        have ht0 : 0 < t := hδ.trans_le ht.1
        have hnum : t ^ k * p.eval (-t) ≠ 0 := mul_ne_zero (pow_ne_zero k ht0.ne') hpt'
        have hlog : k * log t + log (p.eval (-t)) - log (p.eval t) ≤ k * -L := by
          simpa only [log_abs, log_div hnum hpt, log_mul (pow_ne_zero k ht0.ne') hpt', log_pow,
            log_exp] using log_le_log (abs_pos.2 (div_ne_zero hnum hpt)) (h t ht hpt)
        rw [← Complex.ofReal_neg, heval, heval, log_abs, log_abs]
        calc (log (p.eval (-t)) - log (p.eval t)) / t ≤ (-(k * L) - k * log t) / t :=
              div_le_div_of_nonneg_right (by linarith) ht0.le
          _ = -(k * L) * (1 / t) - k * (log t / t) := by ring
    _ = -(k * L ^ 2 / 2) := by
        rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hval1, hval2]
        ring

/-- For a nonzero real polynomial `p` of degree at most `n`, where `n ≥ 1`, and `k ≥ 1`, some
`x ∈ [δ, 1]` with `δ = exp (-π √(n / k))` satisfies `p(x) ≠ 0` and
`|x ^ k * p(-x) / p(x)| > δ ^ k`. -/
theorem exists_exp_neg_pi_sqrt_div_pow_lt_abs {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) {p : ℝ[X]}
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ n) :
    ∃ x ∈ Icc (exp (-(π * √(n / k)))) 1, p.eval x ≠ 0 ∧
      exp (-(π * √(n / k))) ^ k < |x ^ k * p.eval (-x) / p.eval x| := by
  have hL : 0 ≤ π * √(n / k) := by positivity
  by_contra! hcon
  have hlt := neg_mul_pi_sq_div_two_lt_integral_log_norm_eval (exp_pos _)
    (exp_le_one_iff.2 (neg_nonpos.2 hL))
    ((Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).2 hp) hn
    (natDegree_map_le.trans hdeg)
  refine (hlt.trans_le (integral_log_norm_eval_le_of_abs_le hL hp hcon)).ne ?_
  rw [mul_pow, sq_sqrt (by positivity)]
  field_simp

/-- **Braess's lemma**: for a nonzero real polynomial `p` of degree at most `n`, where `n ≥ 1`, some
`x ∈ [exp (-π √n), 1]` satisfies `p(x) ≠ 0` and `|x * p(-x) / p(x)| > exp (-π √n)`. -/
theorem exists_exp_neg_pi_sqrt_lt_abs {n : ℕ} (hn : n ≠ 0) {p : ℝ[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ n) :
    ∃ x ∈ Icc (exp (-(π * √n))) 1, p.eval x ≠ 0 ∧
      exp (-(π * √n)) < |x * p.eval (-x) / p.eval x| := by
  simpa using exists_exp_neg_pi_sqrt_div_pow_lt_abs hn one_ne_zero hp hdeg

end TauCeti
