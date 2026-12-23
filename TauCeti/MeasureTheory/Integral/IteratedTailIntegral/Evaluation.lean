/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.IteratedTailIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Single-integral representations and explicit evaluations of iterated tail integrals

This file establishes Cauchy's single-integral representation for `TauCeti.iteratedTailIntegral`
via the triangular Fubini swap on a half-line `TauCeti.integral_Ioi_integral_Ioi_pow_smul`, together
with closed-form evaluation for decaying exponentials.

## Main results

* `TauCeti.iteratedTailIntegral_succ_eq_inv_factorial_smul_integral_Ioi`: Cauchy's repeated
  tail-integral formula
  `iteratedTailIntegral f (n + 1) x = (n !)⁻¹ • ∫ t in Ioi x, (t - x) ^ n • f t` when the
  weighted tail is Bochner integrable.
* `TauCeti.iteratedTailIntegral_exp_neg_mul`: closed form
  `iteratedTailIntegral (fun t ↦ exp (-(a * t))) n x = exp (-(a * x)) / a ^ n` for `0 < a`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- **Cauchy's repeated tail-integral formula.** If `t ↦ (t - x) ^ n • f t` is Bochner integrable
on `(x, ∞)`, then
`iteratedTailIntegral f (n + 1) x = (n !)⁻¹ • ∫ t in Ioi x, (t - x) ^ n • f t`. -/
theorem iteratedTailIntegral_succ_eq_inv_factorial_smul_integral_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} {n : ℕ}
    (hf_top : IntegrableOn (fun t : ℝ ↦ (t - x) ^ n • f t) (Ioi x)) :
    iteratedTailIntegral f (n + 1) x =
      (n.factorial : ℝ)⁻¹ • ∫ t in Ioi x, (t - x) ^ n • f t := by
  by_cases hE : CompleteSpace E
  swap
  · rw [iteratedTailIntegral_succ_of_not_completeSpace hE, integral_of_not_completeSpace hE,
      smul_zero]
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, one_smul, Nat.factorial_zero, Nat.cast_one, inv_one] at hf_top ⊢
    exact iteratedTailIntegral_one_eq_integral_Ioi hf_top
  | succ m ih =>
    have hsub (s : ℝ) (hs : x < s) :
        IntegrableOn (fun t : ℝ ↦ (t - s) ^ m • f t) (Ioi s) := by
      have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi x)) :=
        aestronglyMeasurable_of_integrableOn_sub_pow_smul hf_top
      refine ((hf_top.mono_set (Ioi_subset_Ioi hs.le)).norm.const_mul ((s - x)⁻¹)).mono'
        (((by fun_prop : Continuous fun t : ℝ ↦ (t - s) ^ m).aestronglyMeasurable).smul
          (hf_meas.mono_set (Ioi_subset_Ioi hs.le))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : s < t)
      have htx : 0 < t - x := sub_pos.mpr (hs.trans ht)
      have hts : 0 < t - s := sub_pos.mpr ht
      have hsx : 0 < s - x := sub_pos.mpr hs
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hts.le _),
        Real.norm_of_nonneg (pow_nonneg htx.le _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [inv_mul_eq_div, le_div_iff₀' hsx, pow_succ']
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ hts.le (by linarith) m)
        (pow_nonneg hts.le _) htx.le
    have heq_on : EqOn (iteratedTailIntegral f (m + 1))
        (fun s ↦ (m.factorial : ℝ)⁻¹ • ∫ t in Ioi s, (t - s) ^ m • f t) (Ioi x) :=
      fun s hs ↦ ih (hsub s hs)
    have hint_swap := (integral_Ioi_integral_Ioi_pow_smul hf_top).1
    rw [iteratedTailIntegral_succ_eq_integral_Ioi
        (IntegrableOn.congr_fun (hint_swap.smul (m.factorial : ℝ)⁻¹) heq_on.symm
          measurableSet_Ioi),
      setIntegral_congr_fun measurableSet_Ioi heq_on, integral_smul,
      (integral_Ioi_integral_Ioi_pow_smul hf_top).2, smul_smul]
    congr 1
    simp [Nat.factorial_succ, mul_comm]

/-- Closed form of `iteratedTailIntegral` for a decaying exponential `t ↦ exp (-(a * t))` with
`0 < a`: `iteratedTailIntegral (fun t ↦ exp (-(a * t))) n x = exp (-(a * x)) / a ^ n`. -/
theorem iteratedTailIntegral_exp_neg_mul {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    iteratedTailIntegral (fun t : ℝ ↦ Real.exp (-(a * t))) n x = Real.exp (-(a * x)) / a ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t)) / a ^ n) (Ioi x) :=
      IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) x).mul_const (a ^ n)⁻¹)
        (fun _ _ ↦ by rw [← neg_mul, div_eq_mul_inv]) measurableSet_Ioi
    rw [iteratedTailIntegral_succ_eq_integral_Ioi
        (hint.congr_fun (fun t _ ↦ (ih t).symm) measurableSet_Ioi),
      setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ih t)]
    simp_rw [div_eq_mul_inv, ← neg_mul]
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
    field_simp [ha.ne']; ring

end TauCeti
