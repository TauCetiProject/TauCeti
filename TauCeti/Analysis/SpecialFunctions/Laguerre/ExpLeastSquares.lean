/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Laguerre.Measure
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.OrthogonalPolynomials.Laguerre
import TauCeti.Analysis.OrthogonalPolynomials.LeastSquares
import TauCeti.Analysis.Polynomial.InterpolationError
import TauCeti.Analysis.SpecialFunctions.Laguerre.Orthogonality
import TauCeti.MeasureTheory.Integral.IntervalIntegral.VanishingMoments

/-!
# Least-squares approximation of an exponential for the Laguerre weight

For `r < 1 / 2` the function `e^{r t}` is square integrable for the weight `e^{-t}` on `(0, ∞)`. Its
Laguerre coefficients `∫ e^{-t} e^{r t} Lₖ(t) dt = (-r)ᵏ / (1 - r)^{k+1}` form a geometric
sequence, so the least value of `∫ e^{-t} (e^{r t} - q(t))² dt` over the real polynomials `q` of
degree at most `n` is `(r / (1 - r))^{2n+2} / (1 - 2r)`. For `r = 1 / 4` this is `2 / 3^{2n+2}`.

For `0 ≤ r < 1 / 2` the approximation on a bounded interval `[0, a]` is almost as hard: replacing
the half-line by `[0, a]` lowers the least value by at most
`∫ t in Ioi a, e^{-t} e^{2 r t} dt = e^{-(1 - 2r) a} / (1 - 2r)`. The reason is that the best
approximation `s` on `[0, a]` interpolates `e^{r t}` at `n + 1` points of `(0, a)`, whence
`0 ≤ s(t) ≤ e^{r t}` for `t ≥ a`, so `s` is also a good approximation on `(a, ∞)`.

## Main results

* `Polynomial.memLp_two_exp_mul_laguerreMeasure`: `e^{r t}` is square integrable for the Laguerre
  measure of parameter `α > -1`.
* `Polynomial.isLeast_integral_sq_exp_mul_sub_eval_laguerreMeasure`: the least weighted square
  error on `(0, ∞)`.
* `Polynomial.pow_div_le_integral_exp_neg_mul_sq_exp_mul_sub_eval_add`: the lower bound for the
  weighted square error on `[0, a]`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, §5, (5.12)–(5.13), p. 141, for `r = 1 / 4`.
-/

public section

open MeasureTheory Real Set TauCeti.OrthogonalPolynomials

namespace Polynomial

/-- For `α > -1` and `r < 1 / 2` the function `e^{r t}` is square integrable for the Laguerre
measure `t ^ α e^{-t} dt` on `(0, ∞)`. -/
theorem memLp_two_exp_mul_laguerreMeasure {α r : ℝ} (hα : -1 < α) (hr : r < 1 / 2) :
    MemLp (fun t ↦ exp (r * t)) 2 (laguerreMeasure α) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  refine (integrable_exp_mul_abs_laguerreMeasure (a := 2 * r) hα (by linarith)).congr ?_
  filter_upwards [ae_mem_Ioi_laguerreMeasure α] with t ht
  rw [abs_of_pos ht, ← exp_natCast_mul]
  ring_nf

/-- The square errors `1 / (1 - 2r) - ∑ k ≤ n, ((-r)ᵏ / (1 - r)^{k+1})²` form a geometric
sequence. -/
private theorem one_div_sub_sum_sq_eq {r : ℝ} (hr : r < 1 / 2) (n : ℕ) :
    1 / (1 - 2 * r) - ∑ k ∈ Finset.range (n + 1), ((-r) ^ k / (1 - r) ^ (k + 1)) ^ 2 =
      (r / (1 - r)) ^ (2 * n + 2) / (1 - 2 * r) := by
  have h1 : 1 - r ≠ 0 := by linarith
  have h2 : 1 - 2 * r ≠ 0 := by linarith
  have hterm (k : ℕ) : ((-r) ^ k / (1 - r) ^ (k + 1)) ^ 2 =
      (r / (1 - r)) ^ (2 * k) * (1 / (1 - r) ^ 2) := by
    rw [pow_succ (1 - r), ← div_div, ← div_pow, div_eq_mul_one_div, mul_pow, ← pow_mul',
      neg_div, (even_two_mul k).neg_pow, div_pow 1, one_pow]
  have hstep : 1 / (1 - 2 * r) - 1 / (1 - r) ^ 2 = (r / (1 - r)) ^ 2 / (1 - 2 * r) := by
    field_simp
    ring
  simp only [hterm]
  induction n with
  | zero => simpa using hstep
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    linear_combination (r / (1 - r)) ^ (2 * n + 2) * hstep

/-- **Least-squares approximation of an exponential.** For `r < 1 / 2`, the least value of
`∫ e^{-t} (e^{r t} - q(t))² dt` over `(0, ∞)`, for real polynomials `q` of degree at most `n`, is
`(r / (1 - r))^{2n+2} / (1 - 2r)`. -/
theorem isLeast_integral_sq_exp_mul_sub_eval_laguerreMeasure {r : ℝ} (hr : r < 1 / 2) (n : ℕ) :
    IsLeast ((fun q : ℝ[X] ↦ ∫ t, (exp (r * t) - q.eval t) ^ 2 ∂laguerreMeasure 0) ''
      {q | q.natDegree ≤ n}) ((r / (1 - r)) ^ (2 * n + 2) / (1 - 2 * r)) := by
  have hμ := isOrthogonalityMeasure_laguerreMeasure (α := 0) neg_one_lt_zero
  have hp := isOrthogonal_laguerre (α := 0) neg_one_lt_zero
  have hf := memLp_two_exp_mul_laguerreMeasure neg_one_lt_zero hr
  have hnorm (k : ℕ) : normSq (laguerreMeasure 0) (laguerre 0) k = 1 := by
    rw [normSq_laguerre neg_one_lt_zero, add_zero, Gamma_nat_eq_factorial,
      div_self (Nat.cast_ne_zero.2 k.factorial_ne_zero)]
  have hcoeff {ρ : ℝ} (hρ : ρ < 1) (k : ℕ) :
      ∫ t, exp (ρ * t) * (laguerre 0 k).eval t ∂laguerreMeasure 0 =
        (-ρ) ^ k / (1 - ρ) ^ (k + 1) := by
    rw [integral_exp_mul_mul_laguerre_laguerreMeasure neg_one_lt_zero hρ, add_zero,
      Gamma_nat_eq_factorial, div_self (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_mul]
    norm_cast
  -- The square error of the partial sum, by Pythagoras' theorem.
  have hsq : ∫ t, exp (r * t) ^ 2 ∂laguerreMeasure 0 = 1 / (1 - 2 * r) := by
    have h := hcoeff (ρ := 2 * r) (by linarith) 0
    simp only [laguerre_zero, eval_one, mul_one, pow_zero, zero_add, pow_one] at h
    rw [← h]
    exact integral_congr_ae (.of_forall fun t ↦ by simp only [← exp_natCast_mul]; ring_nf)
  have hpyth := integral_sq_sub_eval_eq_add hμ.integrable_pow hp hf (q := 0) (n := n) (by simp)
  rw [← one_div_sub_sum_sq_eq hr]
  simp only [eval_zero, sub_zero, hsq] at hpyth
  rw [integral_sq_sum_mul_eval _ (fun k _ ↦ (hμ.memLp_eval ENNReal.ofNat_ne_top _).const_mul _)
    fun i _ j _ hij ↦ hp.pairing_eq_zero i j hij] at hpyth
  simp only [hnorm, hcoeff (hr.trans (by norm_num)), div_one, mul_one] at hpyth
  have hle (q : ℝ[X]) (hq : q.natDegree ≤ n) :=
    integral_sq_sub_partialSum_le hμ.integrable_pow hp hf.aestronglyMeasurable hq
  simp only [hnorm, hcoeff (hr.trans (by norm_num)), div_one] at hle
  refine ⟨⟨∑ k ∈ Finset.range (n + 1), C ((-r) ^ k / (1 - r) ^ (k + 1)) * laguerre 0 k,
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_le _ _).trans
      ((natDegree_laguerre_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))), ?_⟩, ?_⟩
  · simp only [eval_finsetSum, eval_mul, eval_C]
    exact eq_sub_of_add_eq hpyth.symm
  · rintro _ ⟨q, hq, rfl⟩
    exact (eq_sub_of_add_eq hpyth.symm).symm.trans_le (hle q hq)

/-! ### The approximation on a bounded interval -/

/-- Over `(0, a]` the integral for the Laguerre measure of parameter `0` is an interval
integral. -/
private theorem setIntegral_Iic_laguerreMeasure_zero {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    ∫ t in Iic a, f t ∂laguerreMeasure 0 = ∫ t in (0)..a, exp (-t) * f t := by
  rw [setIntegral_laguerreMeasure, inter_comm, Ioi_inter_Iic, intervalIntegral.integral_of_le ha]
  simp only [rpow_zero, one_mul, smul_eq_mul]

/-- A polynomial of degree at most `n` that interpolates `e^{r t}`, `r ≥ 0`, at `n + 1` points of
`(0, a)` lies between `0` and `e^{r t}` for `t ≥ a`. -/
private theorem eval_mem_Icc_exp_of_forall_eval_eq {r a : ℝ} (hr : 0 ≤ r) {n : ℕ}
    {s : ℝ[X]} (hs : s.natDegree ≤ n) {Z : Finset ℝ} (hcard : Z.card = n + 1)
    (hZ : ∀ z ∈ Z, z ∈ Ioo 0 a) (heval : ∀ z ∈ Z, s.eval z = exp (r * z)) {t : ℝ} (ht : a ≤ t) :
    s.eval t ∈ Icc 0 (exp (r * t)) := by
  obtain ⟨z, hz⟩ : Z.Nonempty := Finset.card_pos.1 (hcard ▸ n.succ_pos)
  have h0t : 0 < t := (hZ z hz).1.trans ((hZ z hz).2.trans_le ht)
  have hdeg : s.degree < Z.card :=
    degree_le_natDegree.trans_lt (by rw [hcard]; exact_mod_cast Nat.lt_succ_of_le hs)
  rw [Lagrange.eq_interpolate_of_eval_eq (v := id) ((fun t ↦ exp (r * t)) ∘ id)
    (injOn_id _) hdeg heval]
  refine TauCeti.eval_interpolate_mem_Icc_of_iteratedDerivWithin_nonneg
    (a := 0) (b := t) (f := fun t ↦ exp (r * t)) (ContDiff.contDiffOn (by fun_prop))
    (fun k _ y hy ↦ ?_) (injOn_id _) ⟨h0t.le, le_rfl⟩
    fun z hz ↦ ⟨(hZ z hz).1.le, (hZ z hz).2.le.trans ht⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h0t)
    (ContDiff.contDiffAt (by fun_prop)) hy, iteratedDeriv_exp_const_mul]
  positivity

/-- A best approximation `s` of `e^{r t}`, `r ≥ 0`, by polynomials of degree at most `n` for the
weight `e^{-t}` on `(0, a]` lies between `0` and `e^{r t}` for `t ≥ a`. For `a ≤ 0` the interval is
empty and `s = 0` will do. -/
private theorem exists_eval_mem_Icc_exp_and_setIntegral_sq_le {r : ℝ} (hr0 : 0 ≤ r) (a : ℝ)
    (n : ℕ) :
    ∃ s : ℝ[X], s.natDegree ≤ n ∧ (∀ t, a ≤ t → s.eval t ∈ Icc 0 (exp (r * t))) ∧
      ∀ q : ℝ[X], q.natDegree ≤ n →
        ∫ t in Iic a, (exp (r * t) - s.eval t) ^ 2 ∂laguerreMeasure 0 ≤
          ∫ t in Iic a, (exp (r * t) - q.eval t) ^ 2 ∂laguerreMeasure 0 := by
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨0, by simp, fun t _ ↦ by simpa using exp_nonneg _, fun q _ ↦ ?_⟩
    have h : Iic a ∩ Ioi 0 = ∅ := by rw [inter_comm, Ioi_inter_Iic, Ioc_eq_empty ha.not_gt]
    simp only [setIntegral_laguerreMeasure, h, Measure.restrict_empty, integral_zero_measure,
      le_refl]
  set μ := (laguerreMeasure 0).restrict (Iic a)
  have hint (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) μ :=
    ((isOrthogonalityMeasure_laguerreMeasure neg_one_lt_zero).integrable_pow k).restrict
  have hp := isOrthogonal_monic hint
  have hf : MemLp (fun t ↦ exp (r * t)) 2 μ := by
    have := isFiniteMeasure_laguerreMeasure neg_one_lt_zero
    refine .of_bound (by fun_prop) (exp (r * a)) (ae_restrict_of_forall_mem measurableSet_Iic ?_)
    intro t ht
    rw [norm_of_nonneg (exp_nonneg _), exp_le_exp]
    exact mul_le_mul_of_nonneg_left ht hr0
  set s : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
    C ((∫ y, exp (r * y) * (monic μ k).eval y ∂μ) / normSq μ (monic μ) k) * monic μ k with hsdef
  have hs (t : ℝ) : s.eval t = ∑ k ∈ Finset.range (n + 1),
      (∫ y, exp (r * y) * (monic μ k).eval y ∂μ) / normSq μ (monic μ) k * (monic μ k).eval t := by
    simp only [hsdef, eval_finsetSum, eval_mul, eval_C]
  have hdeg : s.natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_le _ _).trans
      ((natDegree_monic μ k).le.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  -- The error is orthogonal to the polynomials of degree at most `n`, so it has `n + 1` zeros.
  obtain ⟨Z, hcard, hZ, hZ0⟩ :=
    TauCeti.exists_finset_card_eq_forall_eq_zero_of_integral_mul_pow_eq_zero ha (N := n + 1)
      (g := fun t ↦ exp (-t) * (exp (r * t) - s.eval t))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.continuousOn (by fun_prop))
      fun k hk ↦ by
        have h := integral_sub_partialSum_mul_eval_eq_zero hint hp hf (n := n) (q := X ^ k)
          ((natDegree_X_pow_le k).trans (Nat.lt_succ_iff.1 hk))
        simp only [← hs, eval_pow, eval_X] at h
        simpa only [mul_assoc] using (setIntegral_Iic_laguerreMeasure_zero ha.le _).symm.trans h
  refine ⟨s, hdeg, fun t ht ↦ eval_mem_Icc_exp_of_forall_eval_eq hr0 hdeg hcard hZ
    (fun z hz ↦ ?_) ht, fun q hq ↦ ?_⟩
  · exact (sub_eq_zero.1 ((mul_eq_zero.1 (hZ0 z hz)).resolve_left (exp_ne_zero _))).symm
  · simpa only [← hs] using integral_sq_sub_partialSum_le hint hp hf.aestronglyMeasurable hq

/-- **Least-squares approximation of an exponential on a bounded interval.** For `0 ≤ r < 1 / 2`
and `a ≥ 0`, every real polynomial `q` of degree at most `n` satisfies
`(r / (1 - r))^{2n+2} / (1 - 2r) ≤
  ∫ t in 0..a, e^{-t} (e^{r t} - q(t))² dt + e^{-(1 - 2r) a} / (1 - 2r)`. The left side is the
least square error on the whole half-line. -/
theorem pow_div_le_integral_exp_neg_mul_sq_exp_mul_sub_eval_add {r a : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1 / 2) (ha : 0 ≤ a) {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    (r / (1 - r)) ^ (2 * n + 2) / (1 - 2 * r) ≤
      (∫ t in (0)..a, exp (-t) * (exp (r * t) - q.eval t) ^ 2) +
        exp (-(1 - 2 * r) * a) / (1 - 2 * r) := by
  have h2r : 0 < 1 - 2 * r := by linarith
  obtain ⟨s, hs, hmem, hle⟩ := exists_eval_mem_Icc_exp_and_setIntegral_sq_le hr0 a n
  have hf := memLp_two_exp_mul_laguerreMeasure neg_one_lt_zero hr
  have hsq : Integrable (fun t ↦ (exp (r * t) - s.eval t) ^ 2) (laguerreMeasure 0) :=
    (hf.sub ((isOrthogonalityMeasure_laguerreMeasure neg_one_lt_zero).memLp_eval
      ENNReal.ofNat_ne_top s)).integrable_sq
  have htail : ∫ t in Ioi a, (exp (r * t) - s.eval t) ^ 2 ∂laguerreMeasure 0 ≤
      exp (-(1 - 2 * r) * a) / (1 - 2 * r) := by
    calc _ ≤ ∫ t in Ioi a, exp (r * t) ^ 2 ∂laguerreMeasure 0 := by
          refine setIntegral_mono_on hsq.integrableOn hf.integrable_sq.integrableOn
            measurableSet_Ioi fun t ht ↦ ?_
          obtain ⟨h0, h1⟩ := hmem t (le_of_lt ht)
          exact pow_le_pow_left₀ (sub_nonneg.2 h1) (sub_le_self _ h0) 2
      _ = ∫ t in Ioi a, exp (-(1 - 2 * r) * t) := by
          rw [setIntegral_laguerreMeasure, Ioi_inter_Ioi, max_eq_left ha]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          simp only [rpow_zero, one_mul, smul_eq_mul, ← exp_natCast_mul, ← exp_add]
          ring_nf
      _ = _ := by rw [integral_exp_mul_Ioi (neg_neg_of_pos h2r), neg_div_neg_eq]
  calc _ ≤ ∫ t, (exp (r * t) - s.eval t) ^ 2 ∂laguerreMeasure 0 :=
        (isLeast_integral_sq_exp_mul_sub_eval_laguerreMeasure hr n).2 ⟨s, hs, rfl⟩
    _ = (∫ t in Iic a, (exp (r * t) - s.eval t) ^ 2 ∂laguerreMeasure 0) +
          ∫ t in Ioi a, (exp (r * t) - s.eval t) ^ 2 ∂laguerreMeasure 0 := by
        rw [← integral_add_compl measurableSet_Iic hsq, compl_Iic]
    _ ≤ _ := add_le_add ((hle q hq).trans_eq (setIntegral_Iic_laguerreMeasure_zero ha _)) htail

end Polynomial
