/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder
import Mathlib.Analysis.Complex.PhragmenLindelof
import TauCeti.Analysis.SpecialFunctions.Complex.Log.NearZero
import TauCeti.Analysis.SpecialFunctions.Gamma.ModulusProduct

/-!
# Positivity of the real part of the Stirling remainder

The remainder in the logarithmic Stirling formula has strictly positive real part throughout
the closed right half-plane, except at the origin. This gives a lower bound for the modulus
of Gamma with its exact Stirling main term.

The imaginary-axis boundary values follow from the reflection formula for Gamma. To extend
positivity to the interior, apply the half-plane maximum principle to `exp (-2 ξ(z))`.
The recurrence for Gamma rewrites this function as
`2π z exp (2 (z log z - z - logGamma (z + 1)))`, which is continuous at the origin with value zero.
Stieltjes' sector bound controls it at infinity. Strictness follows from the maximum modulus
principle and positivity on the positive real axis.

## References

* [NIST DLMF, §5.9 (Binet's formulas)](https://dlmf.nist.gov/5.9).
-/

public section

open Complex Real Filter Set Topology Asymptotics

namespace TauCeti

private noncomputable def inverseStirlingFactor (z : ℂ) : ℂ :=
  (2 * π : ℝ) * z * Complex.exp (2 * (z * Complex.log z - z - logGamma (z + 1)))

private theorem inverseStirlingFactor_eq_exp {z : ℂ} (hz : z ∈ slitPlane) :
    inverseStirlingFactor z = Complex.exp (-2 * stirlingRemainder z) := by
  have h : -2 * stirlingRemainder z =
      ((Real.log (2 * π) : ℝ) : ℂ) + Complex.log z +
        2 * (z * Complex.log z - z - logGamma (z + 1)) := by
    rw [stirlingRemainder_def, logGamma_add_one hz]
    push_cast
    ring
  rw [inverseStirlingFactor, h, Complex.exp_add, Complex.exp_add,
    Complex.exp_log (slitPlane_ne_zero hz), ← Complex.ofReal_exp, Real.exp_log (by positivity)]

private theorem diffContOnCl_inverseStirlingFactor :
    DiffContOnCl ℂ inverseStirlingFactor {z : ℂ | 0 < z.re} := by
  have hshift {z : ℂ} (hz : 0 ≤ z.re) : z + 1 ∈ slitPlane :=
    Or.inl (by simp; linarith)
  constructor
  · intro z hz
    have hlog := (Complex.hasDerivAt_log (Or.inl hz)).differentiableAt
    have hG := differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds (hshift hz.le))
    exact (((differentiableAt_const ((2 * π : ℝ) : ℂ)).mul differentiableAt_id).mul
      (((differentiableAt_const (2 : ℂ)).mul
        (((differentiableAt_id.mul hlog).sub differentiableAt_id).sub
          (hG.comp z (differentiableAt_id.add_const 1)))).cexp)).differentiableWithinAt
  · rw [Complex.closure_setOfPred_lt_re]
    intro z hz
    have hG := (differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds (hshift hz))).continuousAt
    have hmul : ContinuousAt (fun w : ℂ ↦ w * Complex.log w) z := by
      by_cases hz0 : z = 0
      · subst z
        exact (show Tendsto (fun w : ℂ ↦ w * Complex.log w) (𝓝 0)
          (𝓝 ((0 : ℂ) * Complex.log 0)) by simpa using Complex.tendsto_mul_log_nhds_zero)
      · exact continuousAt_id.mul (continuousAt_clog
          (mem_slitPlane_of_re_nonneg_of_ne_zero hz hz0))
    exact ((continuousAt_const.mul continuousAt_id).mul
      ((continuousAt_const.mul ((hmul.sub continuousAt_id).sub
        (hG.comp (f := fun w : ℂ ↦ w + 1) (continuousAt_id.add_const 1)))).cexp)).continuousWithinAt

private theorem norm_inverseStirlingFactor {z : ℂ} (hz : z ∈ slitPlane) :
    ‖inverseStirlingFactor z‖ = Real.exp (-2 * (stirlingRemainder z).re) := by
  rw [inverseStirlingFactor_eq_exp hz, Complex.norm_exp]
  congr 1
  simp

private theorem norm_inverseStirlingFactor_mul_I {t : ℝ} (ht : t ≠ 0) :
    ‖inverseStirlingFactor (t * I)‖ = 1 - Real.exp (-2 * π * |t|) := by
  have hG : (t : ℂ) * I + 1 ∈ slitPlane := Or.inl (by simp)
  have hpos : 0 < ‖Complex.Gamma ((t : ℂ) * I + 1)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp))
  have harg : t * ((t : ℂ) * I).arg = |t| * (π / 2) := by
    rcases ht.lt_or_gt with ht | ht
    · rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨by simp, by simpa using ht⟩, abs_of_neg ht]
      ring
    · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp, by simpa using ht⟩, abs_of_pos ht]
  have he : (2 * ((t : ℂ) * I * Complex.log ((t : ℂ) * I) - t * I -
      logGamma ((t : ℂ) * I + 1))).re =
      -π * |t| - 2 * Real.log ‖Complex.Gamma ((t : ℂ) * I + 1)‖ := by
    rw [mul_re, sub_re, sub_re, mul_re, logGamma_re hG]
    simp only [re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im, mul_re, mul_im,
      log_re, log_im, zero_mul, mul_zero, sub_zero, zero_sub, mul_one, add_zero]
    nlinarith [harg]
  have hs : ‖Complex.Gamma ((t : ℂ) * I + 1)‖ ^ 2 =
      π * |t| / Real.sinh (π * |t|) := by
    rw [add_comm, norm_Gamma_one_add_mul_I_sq ht]
    rcases ht.lt_or_gt with ht | ht
    · rw [abs_of_neg ht, mul_neg, Real.sinh_neg]
      ring
    · rw [abs_of_pos ht]
  have hnorm : ‖inverseStirlingFactor (t * I)‖ =
      (2 * π) * |t| * Real.exp
        (-π * |t| - 2 * Real.log ‖Complex.Gamma ((t : ℂ) * I + 1)‖) := by
    simp [inverseStirlingFactor, Complex.norm_exp, he, abs_of_nonneg pi_pos.le]
  have hexp : Real.exp (2 * Real.log ‖Complex.Gamma ((t : ℂ) * I + 1)‖) =
      ‖Complex.Gamma ((t : ℂ) * I + 1)‖ ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hpos, sq]
  rw [hnorm, Real.exp_sub, hexp, hs, neg_mul]
  calc
    _ = 2 * (Real.exp (-(π * |t|)) * Real.sinh (π * |t|)) := by
      have ha : π * |t| ≠ 0 := mul_ne_zero pi_ne_zero (abs_ne_zero.mpr ht)
      field_simp [ha, Real.sinh_ne_zero.mpr ha]
    _ = Real.exp (-(π * |t|)) * Real.exp (π * |t|) -
        Real.exp (-(π * |t|)) * Real.exp (-(π * |t|)) := by
      rw [Real.sinh_eq]
      ring
    _ = _ := by
      have hneg : -(π * |t|) + -(π * |t|) = -2 * π * |t| := by ring
      rw [← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, hneg]

private theorem norm_inverseStirlingFactor_le_one {z : ℂ} (hz : 0 ≤ z.re) :
    ‖inverseStirlingFactor z‖ ≤ 1 := by
  have hbound {w : ℂ} (hw : 0 ≤ w.re) (hn : 1 ≤ ‖w‖) :
      ‖inverseStirlingFactor w‖ ≤ Real.exp 1 := by
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hslit := mem_slitPlane_of_re_nonneg_of_ne_zero hw hw0
    rw [norm_inverseStirlingFactor hslit, Real.exp_le_exp]
    have hr := norm_stirlingRemainder_lt_of_re_nonneg hw hw0
    have h := (abs_re_le_norm (stirlingRemainder w)).trans hr.le
    have hd : 1 / (6 * ‖w‖) ≤ 1 / 6 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith [(abs_le.mp h).1]
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real
    diffContOnCl_inverseStirlingFactor
    ⟨0, by norm_num, 0, IsBigO.of_bound (Real.exp 1) ?_⟩ ?_ ?_ hz
  · rw [eventually_inf_principal]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with w hw hn
    simpa using hbound hn.le hw
  · refine ⟨Real.exp 1, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact hbound (by simpa using (by linarith : 0 ≤ x))
      (by simpa [abs_of_nonneg (by linarith : 0 ≤ x)] using hx)
  · intro t
    by_cases ht : t = 0
    · simp [ht, inverseStirlingFactor]
    · rw [norm_inverseStirlingFactor_mul_I ht]
      exact sub_le_self _ (Real.exp_pos _).le

/-- The real part of the logarithmic Stirling remainder is strictly positive on the closed
right half-plane, away from the origin. -/
theorem stirlingRemainder_re_pos {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    0 < (stirlingRemainder z).re := by
  have hslit := mem_slitPlane_of_re_nonneg_of_ne_zero hz hz0
  suffices h : ‖inverseStirlingFactor z‖ < 1 by
    rw [norm_inverseStirlingFactor hslit, Real.exp_lt_one_iff] at h
    linarith
  rcases hz.eq_or_lt with hre | hre
  · have heq : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [← hre]
    have him : z.im ≠ 0 := by intro h; exact hz0 (by rw [heq, h]; simp)
    rw [heq, norm_inverseStirlingFactor_mul_I him]
    exact sub_lt_self _ (Real.exp_pos _)
  · refine lt_of_le_of_ne (norm_inverseStirlingFactor_le_one hz) ?_
    intro heq
    have hconn : IsPreconnected {w : ℂ | 0 < w.re} :=
      (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
    have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hconn
      (isOpen_lt continuous_const Complex.continuous_re)
      diffContOnCl_inverseStirlingFactor.differentiableOn hre
      (fun w hw ↦ (norm_inverseStirlingFactor_le_one hw.le).trans_eq heq.symm)
    have h1 := hconst (x := (1 : ℂ)) (by simp)
    have h1lt : ‖inverseStirlingFactor 1‖ < 1 := by
      rw [norm_inverseStirlingFactor one_mem_slitPlane, Real.exp_lt_one_iff]
      have hpos := stirlingRemainder_ofReal_re_pos (x := 1) zero_lt_one
      norm_num only [Complex.ofReal_one] at hpos
      linarith
    exact h1lt.ne (h1.trans heq)

end TauCeti
