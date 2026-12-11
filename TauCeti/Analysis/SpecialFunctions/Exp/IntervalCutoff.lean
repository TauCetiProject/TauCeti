/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Smooth exponential cutoff on an interval

The cutoff vanishes at both endpoints of an interval of length `L` and
takes values in `[0, 1]` between them when the scale is nonnegative. At a
positive scale, the integrals of its squared derivative and one minus
its square are bounded independently of `L`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 9.47.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Set MeasureTheory intervalIntegral
open scoped ContDiff

namespace TauCeti

/-- Endpoint-zero smooth exponential cutoff with independent length and scale. -/
def exponentialIntervalCutoff (L scale t : ℝ) : ℝ :=
  (1 - Real.exp (-scale * t)) * (1 - Real.exp (-scale * (L - t)))

/-- The exponential cutoff is the product of the two decaying endpoint factors. -/
theorem exponentialIntervalCutoff_def (L scale t : ℝ) :
    exponentialIntervalCutoff L scale t =
      (1 - Real.exp (-scale * t)) * (1 - Real.exp (-scale * (L - t))) := (rfl)

/-- The exponential cutoff is smooth for every real length and scale. -/
theorem contDiff_exponentialIntervalCutoff (L scale : ℝ) :
    ContDiff ℝ ∞ (exponentialIntervalCutoff L scale) := by
  unfold exponentialIntervalCutoff
  fun_prop

/-- The cutoff vanishes at the left endpoint, without sign restrictions. -/
@[simp]
theorem exponentialIntervalCutoff_zero (L scale : ℝ) :
    exponentialIntervalCutoff L scale 0 = 0 := by
  simp [exponentialIntervalCutoff]

/-- The cutoff vanishes at the right endpoint, including a zero-length interval. -/
@[simp]
theorem exponentialIntervalCutoff_self (L scale : ℝ) :
    exponentialIntervalCutoff L scale L = 0 := by
  simp [exponentialIntervalCutoff]

/-- Explicit derivative of the exponential cutoff, valid on the entire real line. -/
theorem hasDerivAt_exponentialIntervalCutoff (L scale t : ℝ) :
    HasDerivAt (exponentialIntervalCutoff L scale)
      (scale * (Real.exp (-scale * t) - Real.exp (-scale * (L - t)))) t := by
  have hA := ((hasDerivAt_id t).const_mul (-scale)).exp
  have hB := (((hasDerivAt_id t).const_sub L).const_mul (-scale)).exp
  unfold exponentialIntervalCutoff
  convert (hA.const_sub 1).mul (hB.const_sub 1) using 1
  · rfl
  · simp only [id_eq]
    ring

/-- At zero scale the cutoff vanishes everywhere. -/
@[simp]
theorem exponentialIntervalCutoff_scale_zero (L t : ℝ) :
    exponentialIntervalCutoff L 0 t = 0 := by
  simp [exponentialIntervalCutoff]

/-- The derivative of the exponential cutoff is a scaled difference of endpoint exponentials. -/
@[simp]
theorem deriv_exponentialIntervalCutoff (L scale t : ℝ) :
    deriv (exponentialIntervalCutoff L scale) t =
      scale * (Real.exp (-scale * t) - Real.exp (-scale * (L - t))) :=
  (hasDerivAt_exponentialIntervalCutoff L scale t).deriv

/-- On a nonnegative-length interval and at nonnegative scale, the cutoff lies in `[0,1]`. -/
theorem exponentialIntervalCutoff_mem_Icc {L scale t : ℝ} (hscale : 0 ≤ scale) (ht : t ∈ Icc 0 L) :
    exponentialIntervalCutoff L scale t ∈ Icc 0 1 := by
  have hA : Real.exp (-scale * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hB : Real.exp (-scale * (L - t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.2])
  have hA0 := (Real.exp_pos (-scale * t)).le
  have hB0 := (Real.exp_pos (-scale * (L - t))).le
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)
  · exact (mul_le_mul (sub_le_self 1 hA0) (sub_le_self 1 hB0)
      (sub_nonneg.mpr hB) zero_le_one).trans_eq (one_mul 1)

/-- One minus the squared cutoff is bounded by the two decaying endpoint exponentials. -/
private theorem one_sub_exponentialIntervalCutoff_sq_le {L scale t : ℝ} (hscale : 0 ≤ scale)
    (ht : t ∈ Icc 0 L) :
    1 - exponentialIntervalCutoff L scale t ^ 2 ≤
      2 * (Real.exp (-scale * t) + Real.exp (-scale * (L - t))) := by
  have hphi := exponentialIntervalCutoff_mem_Icc hscale ht
  have hAB := mul_nonneg (Real.exp_pos (-scale * t)).le
    (Real.exp_pos (-scale * (L - t))).le
  have hlo : 1 - Real.exp (-scale * t) - Real.exp (-scale * (L - t)) ≤
      exponentialIntervalCutoff L scale t := by
    dsimp [exponentialIntervalCutoff]
    nlinarith
  nlinarith [hphi.2, sq_nonneg (1 - exponentialIntervalCutoff L scale t)]

/-- The integral of one minus the squared cutoff is at most `4 / scale`. -/
theorem integral_one_sub_exponentialIntervalCutoff_sq_le {L scale : ℝ}
    (hL : 0 ≤ L) (hscale : 0 < scale) :
    (∫ t : ℝ in 0..L, 1 - exponentialIntervalCutoff L scale t ^ 2) ≤ 4 / scale := by
  have hcont : Continuous (fun t ↦ 1 - exponentialIntervalCutoff L scale t ^ 2) :=
    continuous_const.sub ((contDiff_exponentialIntervalCutoff L scale).continuous.pow 2)
  have h := integral_le_of_le_mul_add_exp (K := 2) hL hscale (by norm_num)
    (hcont.intervalIntegrable 0 L) <|
      (ae_restrict_mem measurableSet_Icc).mono fun _ ht ↦
        one_sub_exponentialIntervalCutoff_sq_le hscale.le ht
  exact h.trans_eq (by ring)

/-- The squared cutoff derivative is bounded by the exponential pair at twice the scale. -/
private theorem deriv_exponentialIntervalCutoff_sq_le (L scale t : ℝ) :
    deriv (exponentialIntervalCutoff L scale) t ^ 2 ≤
      2 * scale ^ 2 * (Real.exp (-(2 * scale) * t) + Real.exp (-(2 * scale) * (L - t))) := by
  rw [deriv_exponentialIntervalCutoff]
  have hsq (u : ℝ) : Real.exp (-(2 * scale) * u) = Real.exp (-scale * u) ^ 2 := by
    have harg : -(2 * scale) * u = 2 * (-scale * u) := by ring
    rw [harg, Real.exp_ofNat_mul]
  rw [hsq, hsq]
  calc
    _ = scale ^ 2 * (Real.exp (-scale * t) - Real.exp (-scale * (L - t))) ^ 2 := by rw [mul_pow]
    _ ≤ scale ^ 2 * (2 * (Real.exp (-scale * t) ^ 2 + Real.exp (-scale * (L - t)) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left ?_ (sq_nonneg scale)
      simpa only [sub_eq_add_neg, neg_sq] using
        (add_sq_le (a := Real.exp (-scale * t)) (b := -Real.exp (-scale * (L - t))))
    _ = _ := by ring

/-- The oriented integral of the squared derivative is at most `2*scale`,
independently of length. -/
theorem integral_deriv_exponentialIntervalCutoff_sq_le {L scale : ℝ}
    (hscale : 0 ≤ scale) :
    (∫ t : ℝ in 0..L, deriv (exponentialIntervalCutoff L scale) t ^ 2) ≤ 2 * scale := by
  by_cases hL : 0 ≤ L
  swap
  · rw [intervalIntegral.integral_symm]
    exact (neg_nonpos.mpr (intervalIntegral.integral_nonneg_of_forall
      (not_le.mp hL).le (fun _ ↦ sq_nonneg _))).trans (mul_nonneg zero_le_two hscale)
  rcases hscale.eq_or_lt with rfl | hscale
  · simp
  have hcont := ((contDiff_exponentialIntervalCutoff L scale).continuous_deriv (by simp)).pow 2
  have h := integral_le_of_le_mul_add_exp (scale := 2 * scale) (K := 2 * scale ^ 2)
    hL (by positivity) (by positivity) (hcont.intervalIntegrable 0 L)
    (ae_of_all _ fun t ↦ deriv_exponentialIntervalCutoff_sq_le L scale t)
  exact h.trans_eq (by field_simp [hscale.ne'])

end TauCeti
