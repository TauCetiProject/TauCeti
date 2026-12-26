/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Error
import TauCeti.Analysis.Analytic.ComplexPower
import TauCeti.Analysis.Analytic.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Evaluating the Padé residual at the boundary of absolute convergence

Write `P, Q` for the numerator and denominator of the diagonal Padé approximant of the
exponential. If the series of `R(z) = exp(-z) P(z) / Q(z) - 1` converges absolutely at a
Banach algebra element `x`, then `Q(x) R(x) = exp(-x) P(x) - Q(x)`. Here `R(x)` denotes
the **sum** of the series. Multiplying through before evaluation avoids assuming that
`Q(x)` is a unit or that the series converges on a larger ball.

At a scalar zero of `Q` this identity would force `P` to vanish too. We rule out common
zeros by cancelling the linear factor in the formal order condition and using uniqueness.
Thus convergence of the scalar majorant at a radius excludes all poles on the closed disk.
-/

public section

open Polynomial NormedSpace
open scoped ENNReal NNReal

namespace TauCeti

/-- The numerator and denominator of any Padé approximant of the exponential have
no common complex zero. -/
theorem eval_padeNum_ne_zero_of_eval_padeDen_eq_zero {k m : ℕ} {z : ℂ}
    (hz : (padeDen k m).eval z = 0) : (padeNum k m).eval z ≠ 0 := by
  intro hp
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨p, hp'⟩ := dvd_iff_isRoot.mpr hp
  obtain ⟨q, hq'⟩ := dvd_iff_isRoot.mpr hz
  have hpn : padeNum k m ≠ 0 := by
    intro he
    simpa [he] using eval_zero_padeNum k m
  have dp := natDegree_le_of_dvd (show p ∣ padeNum k m by rw [hp']; exact dvd_mul_left _ _) hpn
  have dq := natDegree_le_of_dvd (show q ∣ padeDen k m by rw [hq']; exact dvd_mul_left _ _)
    (padeDen_ne_zero k m)
  have hu : IsUnit (↑(X - C z : ℂ[X]) : PowerSeries ℂ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hz0]
  have hd := (isBakerPade_exp_padeNum_padeDen k m).X_pow_dvd
  rw [hp', hq', Polynomial.coe_mul, Polynomial.coe_mul, mul_left_comm, ← mul_sub,
    hu.dvd_mul_left] at hd
  obtain ⟨-, hq⟩ := eq_C_mul_padeNum_and_eq_C_mul_padeDen
    (dp.trans (natDegree_padeNum_le k m)) (dq.trans (natDegree_padeDen_le k m)) hd
  have he : (X - C z) * C (q.eval 0) = 1 := by
    apply mul_right_cancel₀ (padeDen_ne_zero k m)
    rw [one_mul, mul_assoc, ← hq, ← hq']
  simpa using congrArg (eval z) he

private theorem taylorSeries_eval_zero (p : ℂ[X]) :
    taylorSeries (fun z ↦ p.eval z) 0 = (p : PowerSeries ℂ) := by
  have hid : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  rw [hid.taylorSeries_eval p, taylorSeries_id]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.coe_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C,
      PowerSeries.algebraMap_eq, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X]

private noncomputable def residualSeries (m : ℕ) : PowerSeries ℂ :=
  taylorSeries
    (fun z ↦ Complex.exp (-z) * ((padeNum m m).eval z / (padeDen m m).eval z) - 1) 0

private theorem coeff_residualSeries (m n : ℕ) :
    PowerSeries.coeff n (residualSeries m) = padeResidualCoeff m n := by
  rw [residualSeries, padeResidualCoeff_def]
  exact AnalyticAt.coeff_taylorSeries_eq_iteratedDeriv_div
    (analyticAt_exp_neg_mul_padeNum_div_padeDen_sub_one m) n

private theorem mul_residualSeries (m : ℕ) :
    (padeDen m m : PowerSeries ℂ) * residualSeries m =
      PowerSeries.rescale (-1) (PowerSeries.exp ℂ) * (padeNum m m : PowerSeries ℂ) -
        (padeDen m m : PowerSeries ℂ) := by
  have ha (p : ℂ[X]) : AnalyticAt ℂ (fun z ↦ p.eval z) 0 :=
    AnalyticOnNhd.eval_polynomial _ 0 trivial
  have he : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (-1 * z)) 0 := by fun_prop
  rw [← taylorSeries_eval_zero, residualSeries,
    ← taylorSeries_mul (ha _) (analyticAt_exp_neg_mul_padeNum_div_padeDen_sub_one m),
    ← taylorSeries_cexp_const_mul_zero, ← taylorSeries_eval_zero,
    ← taylorSeries_mul he (ha _), ← taylorSeries_sub (he.mul (ha _)) (ha _)]
  apply taylorSeries_congr
  filter_upwards [(ha (padeDen m m)).continuousAt.eventually_ne (y := 0) (by simp)] with z hz
  simp only [Pi.mul_apply, Pi.sub_apply, neg_one_mul]
  field_simp

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

private theorem hasSum_coeff_mul {x : 𝔸} {p q : PowerSeries ℂ} {u v : 𝔸}
    (hp : HasSum (fun i ↦ PowerSeries.coeff i p • x ^ i) u)
    (hq : HasSum (fun i ↦ PowerSeries.coeff i q • x ^ i) v)
    (hp' : Summable fun i ↦ ‖PowerSeries.coeff i p • x ^ i‖)
    (hq' : Summable fun i ↦ ‖PowerSeries.coeff i q • x ^ i‖) [CompleteSpace 𝔸] :
    HasSum (fun i ↦ PowerSeries.coeff i (p * q) • x ^ i) (u * v) := by
  rw [← hp.tsum_eq, ← hq.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp' hq']
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hp' hq').of_norm.hasSum.congr_fun
    fun n ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Finset.mem_antidiagonal.mp hij]

private theorem polynomial_sums (p : ℂ[X]) (x : 𝔸) :
    HasSum (fun i ↦ PowerSeries.coeff i (p : PowerSeries ℂ) • x ^ i) (aeval x p) ∧
      Summable fun i ↦ ‖PowerSeries.coeff i (p : PowerSeries ℂ) • x ^ i‖ := by
  have hd (i : ℕ) (hi : i ∉ Finset.range (p.natDegree + 1)) : p.coeff i • x ^ i = 0 := by
    rw [coeff_eq_zero_of_natDegree_lt (by simp at hi; omega), zero_smul]
  simp only [Polynomial.coeff_coe, aeval_eq_sum_range]
  exact ⟨hasSum_sum_of_ne_finset_zero hd, (hasSum_sum_of_ne_finset_zero
    (s := Finset.range (p.natDegree + 1)) (f := fun i ↦ ‖p.coeff i • x ^ i‖)
    (fun i hi ↦ by rw [hd i hi, norm_zero])).summable⟩

variable [CompleteSpace 𝔸]

private theorem exp_sums (x : 𝔸) :
    let e := PowerSeries.rescale (-1) (PowerSeries.exp ℂ)
    HasSum (fun i ↦ PowerSeries.coeff i e • x ^ i) (exp (-x)) ∧
      Summable fun i ↦ ‖PowerSeries.coeff i e • x ^ i‖ := by
  have hs := norm_expSeries_summable' (𝕂 := ℂ) (-x)
  have h (i : ℕ) :
      PowerSeries.coeff i (PowerSeries.rescale (-1) (PowerSeries.exp ℂ)) • x ^ i =
        (i.factorial : ℂ)⁻¹ • (-x) ^ i := by
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_comm, ← smul_smul,
      ← _root_.smul_pow, neg_one_smul]
    simp
  simp only [h, exp_eq_tsum ℂ]
  exact ⟨hs.of_norm.hasSum, hs⟩

/-- Evaluation after clearing the Padé denominator. The norm convergence hypothesis
is on the terms at `x` itself; no assumption on the spectrum of `x` is needed. -/
theorem aeval_padeDen_mul_tsum_padeResidualCoeff {m : ℕ} {x : 𝔸}
    (h : Summable fun i ↦ ‖padeResidualCoeff m i • x ^ i‖) :
    aeval x (padeDen m m) * (∑' i, padeResidualCoeff m i • x ^ i) =
      exp (-x) * aeval x (padeNum m m) - aeval x (padeDen m m) := by
  obtain ⟨hp, hp'⟩ := polynomial_sums (padeNum m m) x
  obtain ⟨hq, hq'⟩ := polynomial_sums (padeDen m m) x
  obtain ⟨he, he'⟩ := exp_sums x
  simp_rw [← coeff_residualSeries] at h ⊢
  have hs := hasSum_coeff_mul hq h.of_norm.hasSum hq' h
  rw [mul_residualSeries] at hs
  simp only [map_sub, sub_smul] at hs
  exact hs.unique ((hasSum_coeff_mul he hp he' hp').sub hq)

/-- Least modulus of a pole of the diagonal Padé approximant, or `∞` if none exists. -/
noncomputable def padeRadius (m : ℕ) : ℝ≥0∞ :=
  ⨅ z ∈ (padeDen m m).roots, (‖z‖₊ : ℝ≥0∞)

/-- The radius is the infimum over the roots of the denominator. -/
theorem padeRadius_def (m : ℕ) :
    padeRadius m = ⨅ z ∈ (padeDen m m).roots, (‖z‖₊ : ℝ≥0∞) := (rfl)

/-- A finite majorant at `r` rules out poles even on the boundary of the disk. -/
theorem lt_padeRadius_of_summable {m : ℕ} {r : ℝ≥0}
    (h : Summable fun i ↦ ‖padeResidualCoeff m i‖ * (r : ℝ) ^ i) :
    (r : ℝ≥0∞) < padeRadius m := by
  classical
  rw [padeRadius_def]
  simp_rw [← Multiset.mem_toFinset]
  rw [← Finset.inf_eq_iInf, Finset.lt_inf_iff ENNReal.coe_lt_top]
  intro z hz
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (padeDen_ne_zero m m), IsRoot.def] at hz
  rw [ENNReal.coe_lt_coe]
  by_contra! he
  have hle : ‖z‖ ≤ (r : ℝ) := he
  have hs : Summable fun i ↦ ‖padeResidualCoeff m i • z ^ i‖ := by
    refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [norm_smul, norm_pow]
    gcongr
  have hq := aeval_padeDen_mul_tsum_padeResidualCoeff hs
  rw [coe_aeval_eq_eval, hz, zero_mul, sub_zero,
    ← Complex.exp_eq_exp_ℂ] at hq
  exact (mul_ne_zero (Complex.exp_ne_zero _) (eval_padeNum_ne_zero_of_eval_padeDen_eq_zero hz))
    hq.symm

end TauCeti
