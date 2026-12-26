/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced.Connection
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# A lower bound for the zero-balanced series

For `0 < a ≤ 1/2` and `‖x‖ < 1`, the sum
`∑ₖ (a)ₖ² / (k!)² xᵏ (-log x + 2 (ψ(k + 1) - ψ(k + a)))` of the terms of
`TauCeti.zeroBalancedSeries a x` has real part at least `cos (a π)`. For `a < 1/2` this is positive,
so that quotients with these series as denominators can be estimated.

By the connection formula, off the negative real axis the sum is Euler's integral
`∫₀¹ t ^ (a - 1) (1 - t) ^ (a - 1) (1 - (1 - x) t) ^ (-a) dt`. Here `1 - (1 - x) t = (1 - t) + t x`
is a nonzero point of the closed unit disc, so its power `-a` has argument at most `a π ≤ π / 2` in
absolute value and modulus at least `1`, while the other two factors are real and at least `1`.
The bound passes to the negative real axis by continuity from the upper half-plane.

## Main results

* `TauCeti.tsum_zeroBalancedTerm_eq_integral`: Euler's integral for the sum of the terms, on the
  slit unit disc.
* `TauCeti.neg_log_norm_add_le_re_zeroBalancedTerm_zero`: the lower bound `-log ‖x‖ + 4 log 2` for
  the real part of the term `k = 0`.
* `TauCeti.cos_mul_pi_le_re_tsum_zeroBalancedTerm`: the lower bound `cos (a π)`.

## References

* [NIST DLMF, equations 15.6.1 and 15.8.10](https://dlmf.nist.gov/15.8.E10).
* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Lemmas 5.1.20 and 5.2.9, where these series are the denominators of the inverse ratio.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology

namespace TauCeti

/-- For `0 < re a` and `x` in the slit unit disc, the terms of the zero-balanced series sum to
Euler's integral `∫₀¹ t ^ (a - 1) (1 - t) ^ (a - 1) (1 - (1 - x) t) ^ (-a) dt`. -/
theorem tsum_zeroBalancedTerm_eq_integral {a : ℂ} (ha : 0 < a.re) {x : ℂ} (hxs : x ∈ slitPlane)
    (hx : ‖x‖ < 1) :
    ∑' k : ℕ, zeroBalancedTerm a x k =
      ∫ t : ℝ in 0..1, (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (a - 1) *
        (1 - (1 - x) * t) ^ (-a) := by
  have h2 : ∀ n : ℕ, 2 * a ≠ -n := ne_neg_natCast_of_re_pos (by simpa using ha)
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have h := gaussHypergeometric_one_sub_eq_zeroBalancedSeries a hxs hx
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_eq_eulerIntegral
    (by simpa using hxs) ha (by simpa using by linarith), eulerIntegral_def,
    zeroBalancedSeries_def, show 2 * a - a = a by ring, ← mul_assoc, sq, div_eq_mul_inv] at h
  exact (mul_left_cancel₀
    (mul_ne_zero (Gamma_ne_zero h2) (inv_ne_zero (mul_ne_zero hΓ hΓ))) h).symm

/-- For real `0 < a ≤ 1/2`, the term `k = 0` of the zero-balanced series has real part at least
`-log ‖x‖ + 4 log 2`, because `ψ(a) ≤ ψ(1/2) = -γ - 2 log 2`. -/
theorem neg_log_norm_add_le_re_zeroBalancedTerm_zero {a : ℝ} (ha₀ : 0 < a) (ha : a ≤ 1 / 2)
    (x : ℂ) : -Real.log ‖x‖ + 4 * Real.log 2 ≤ (zeroBalancedTerm a x 0).re := by
  have hψ : Real.digamma a ≤ Real.digamma (1 / 2) :=
    Real.monotoneOn_digamma ha₀ (by norm_num : (0 : ℝ) < 1 / 2) ha
  rw [Real.digamma_one_half] at hψ
  have hre : (zeroBalancedTerm a x 0).re =
      -Real.log ‖x‖ - 2 * Real.eulerMascheroniConstant - 2 * Real.digamma a := by
    rw [zeroBalancedTerm_zero, digamma_ofReal]
    simp [log_re]
  linarith

/-- The lower bound `TauCeti.cos_mul_pi_le_re_tsum_zeroBalancedTerm` off the negative real axis:
there Euler's integrand has real part at least `cos (a π)`, because `1 - (1 - x) t` is a nonzero
point of the closed unit disc. -/
private theorem cos_mul_pi_le_re_tsum_zeroBalancedTerm_of_mem_slitPlane {a : ℝ} (ha₀ : 0 < a)
    (ha : a ≤ 1 / 2) {x : ℂ} (hxs : x ∈ slitPlane) (hx : ‖x‖ < 1) :
    Real.cos (a * Real.pi) ≤ (∑' k : ℕ, zeroBalancedTerm a x k).re := by
  have hre : 0 < (a : ℂ).re := by simpa using ha₀
  have hxs' : 1 - (1 - x) ∈ slitPlane := by simpa using hxs
  have hint := intervalIntegrable_eulerIntegrand (a : ℂ) (b := a) (c := 2 * a) hre
    (by simpa using by linarith) hxs'
  rw [show 2 * (a : ℂ) - a = a by ring] at hint
  have hcos : 0 ≤ Real.cos (a * Real.pi) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [tsum_zeroBalancedTerm_eq_integral hre hxs hx,
    ← reCLM_apply, ← reCLM.intervalIntegral_comp_comm hint]
  have hconst : ∫ _ in (0 : ℝ)..1, Real.cos (a * Real.pi) = Real.cos (a * Real.pi) := by simp
  rw [← hconst]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (by simp)
    ⟨reCLM.integrable_comp hint.1, reCLM.integrable_comp hint.2⟩ fun t ht ↦ ?_
  have hs : 0 < 1 - t := by linarith [ht.2]
  set w : ℂ := 1 - (1 - x) * t
  have hw₀ : w ≠ 0 := slitPlane_ne_zero (one_sub_mul_ofReal_mem_slitPlane hxs' ⟨ht.1.le, ht.2.le⟩)
  have hw : ‖w‖ ≤ 1 := by
    have h := norm_add_le (((1 - t : ℝ) : ℂ)) (x * t)
    rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.1.le,
      show ((1 - t : ℝ) : ℂ) + x * t = w by simp only [w]; push_cast; ring] at h
    nlinarith [ht.1]
  have hwa : Real.cos (a * Real.pi) ≤ (w ^ (-(a : ℂ))).re := by
    have h := cos_mul_norm_rpow_le_re_cpow (z := w) (y := -a)
      (by rw [abs_neg, abs_of_pos ha₀]; linarith)
    rw [neg_mul, Real.cos_neg, ofReal_neg] at h
    exact (le_mul_of_one_le_right hcos (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (norm_pos_iff.mpr hw₀) hw (by linarith))).trans h
  have hT : 1 ≤ t ^ (a - 1) * (1 - t) ^ (a - 1) := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le (by linarith))
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs (by linarith [ht.1]) (by linarith))
  have hcast : (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((a : ℂ) - 1) =
      ((t ^ (a - 1) * (1 - t) ^ (a - 1) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cpow ht.1.le, ofReal_cpow hs.le]
    push_cast
    rfl
  rw [reCLM_apply, hcast, re_ofReal_mul]
  exact hwa.trans (le_mul_of_one_le_left (hcos.trans hwa) hT)

/-- **Lower bound for the zero-balanced series.** For `0 < a ≤ 1/2` and `‖x‖ < 1`, the terms of
the zero-balanced series sum to a number with real part at least `cos (a π)`. On the negative real
axis this is the limit of the bound from the upper half-plane. -/
theorem cos_mul_pi_le_re_tsum_zeroBalancedTerm {a : ℝ} (ha₀ : 0 < a) (ha : a ≤ 1 / 2) {x : ℂ}
    (hx : ‖x‖ < 1) : Real.cos (a * Real.pi) ≤ (∑' k : ℕ, zeroBalancedTerm a x k).re := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · have h := neg_log_norm_add_le_re_zeroBalancedTerm_zero ha₀ ha 0
    rw [norm_zero, Real.log_zero] at h
    rw [tsum_zeroBalancedTerm_zero_right]
    linarith [Real.cos_le_one (a * Real.pi), Real.log_two_gt_d9]
  have hK : Gamma (2 * (a : ℂ)) / Gamma a ^ 2 ≠ 0 :=
    div_ne_zero (Gamma_ne_zero_of_re_pos (by simpa using ha₀))
      (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by simpa using ha₀)))
  have hsum (z : ℂ) : ∑' k : ℕ, zeroBalancedTerm a z k =
      (Gamma (2 * (a : ℂ)) / Gamma a ^ 2)⁻¹ * zeroBalancedSeries a z := by
    rw [zeroBalancedSeries_def, inv_mul_cancel_left₀ hK]
  by_cases hxs : x ∈ slitPlane
  · exact cos_mul_pi_le_re_tsum_zeroBalancedTerm_of_mem_slitPlane ha₀ ha hxs hx
  have hcont : ContinuousWithinAt (fun z ↦ (∑' k : ℕ, zeroBalancedTerm a z k).re)
      {z : ℂ | 0 < z.im} x := by
    simp only [hsum]
    exact continuous_re.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul
      ((continuousWithinAt_zeroBalancedSeries a hx₀ hx).mono fun z (hz : 0 < z.im) ↦ hz.le))
  have hcl : x ∈ closure {z : ℂ | 0 < z.im} := by
    rw [mem_slitPlane_iff, not_or, not_not] at hxs
    rw [closure_setOfPred_lt_im]
    exact hxs.2.ge
  have := mem_closure_iff_nhdsWithin_neBot.mp hcl
  refine ge_of_tendsto hcont ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx))] with z hz hzb
  exact cos_mul_pi_le_re_tsum_zeroBalancedTerm_of_mem_slitPlane ha₀ ha
    (mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hz))) (mem_ball_zero_iff.mp hzb)

end TauCeti
