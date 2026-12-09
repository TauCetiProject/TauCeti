/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Exact
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Window
import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannSiegelTheta.Asymptotics

/-!
# The Riemann–von Mangoldt asymptotic

The vertical part of the zeta argument is bounded by the absolutely convergent
Euler logarithm. On the horizontal segment the local expansion of `ζ′/ζ` has a
logarithmic remainder and one simple-pole term for each nearby zero, with
multiplicity. Each such term contributes a bounded change of argument, even
arbitrarily close to its ordinate. Together with the exact count identity and
the Stirling estimate for the Riemann–Siegel theta function this gives an
`O(log T)` error for the inclusive one-sided zero count.

The argument follows the local logarithmic derivative method in E. C. Titchmarsh,
*The Theory of the Riemann Zeta-Function*, 2nd ed., §§9.3–9.4 and §9.6.
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Interval Real Topology

namespace TauCeti.LFunctions

private theorem abs_im_vertical_integral_logDeriv_riemannZeta_le (T : ℝ) :
    |(I • (∫ y in (0 : ℝ)..T, logDeriv riemannZeta (2 + y * I))).im| ≤ 4 := by
  let χ : DirichletCharacter ℂ 1 := 1
  let F := LSeries χ.eulerLogCoeff
  let γ (t : ℝ) : ℂ := 2 + t * I
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have hγ (t : ℝ) : 1 < (γ t).re := by norm_num [γ]
  have hF : EqOn (exp ∘ F) riemannZeta {s : ℂ | 1 < s.re} := by
    intro s hs
    simpa [F] using χ.exp_LSeries_eulerLogCoeff hs
  have hd (t : ℝ) : HasDerivAt (fun y ↦ F (γ y)) (I • logDeriv riemannZeta (γ t)) t := by
    have hdF := (χ.differentiableOn_LSeries_eulerLogCoeff _ (hγ t)).differentiableAt
      (hU.mem_nhds (hγ t))
    have hder := deriv_eq_logDeriv_of_eqOn_exp_comp hU
      χ.differentiableOn_LSeries_eulerLogCoeff hF (hγ t)
    have hdγ : HasDerivAt γ I t := by
      simpa [γ] using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add 2
    simpa only [hder, Function.comp_def] using hdF.hasDerivAt.scomp t hdγ
  have hc : Continuous fun t : ℝ ↦ logDeriv riemannZeta (γ t) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have ht1 : γ t ≠ 1 := by
      intro he
      simpa [he] using hγ t
    exact ((analyticOn_riemannZeta _ ht1).logDeriv
      (riemannZeta_ne_zero_of_one_lt_re (hγ t))).continuousAt.comp
      (by fun_prop : ContinuousAt γ t)
  have hbound (t : ℝ) : ‖F (γ t)‖ ≤ 2 := by
    exact (χ.norm_LSeries_eulerLogCoeff_le (hγ t)).trans
      (riemannZeta_re_le_two (by simp [γ]))
  have hc' : Continuous fun t ↦ I • logDeriv riemannZeta (γ t) := hc.const_smul I
  rw [← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (hc'.intervalIntegrable 0 T)]
  exact (abs_im_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hbound T, hbound 0]))

private theorem near_zero_im_ne_height {T : ℝ}
    (havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0)
    {ρ : ℂ} (h₀ : 0 < ρ.re) (hz : riemannZeta ρ = 0) : ρ.im ≠ T := by
  intro him
  have h₁ := not_le.mp (fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz)
  have hre : ρ.re ∈ [[(-1 : ℝ), 2]] := by
    rw [uIcc_of_le (by norm_num)]
    exact ⟨by linarith, by linarith⟩
  have hfront : ρ ∈ frontier (Rectangle (-1 : ℂ) (2 + T * I)) :=
    mem_frontier_rectangle_of_im_eq (by simpa using hre) (Or.inr (by simpa using him))
  exact zetaEntireCompletion_ne_zero_on_counting_frontier havoid ρ hfront
    (zetaEntireCompletion_eq_zero_iff.mpr ⟨hz, h₀⟩)

private theorem intervalIntegrable_and_abs_im_integral_horizontal_inv_sub_le
    {T : ℝ} {ρ : ℂ} (hρ : ρ.im ≠ T) :
    IntervalIntegrable (fun x : ℝ ↦ (x + T * I - ρ)⁻¹) volume (1 / 2) 2 ∧
      |(∫ x in (1 / 2 : ℝ)..2, (x + T * I - ρ)⁻¹).im| ≤ 2 * π := by
  let γ (x : ℝ) : ℂ := x + T * I - ρ
  have hs (x : ℝ) : γ x ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inr (by simpa [γ, sub_ne_zero] using Ne.symm hρ))
  have hc : Continuous γ := by fun_prop
  have hd (x : ℝ) : HasDerivAt γ 1 x := by
    simpa [γ] using (Complex.ofRealCLM.hasDerivAt.add_const (T * I)).sub_const ρ
  have hi : IntervalIntegrable (fun x ↦ (γ x)⁻¹) volume (1 / 2) 2 :=
    (hc.inv₀ fun t ↦ slitPlane_ne_zero (hs t)).intervalIntegrable _ _
  refine ⟨hi, ?_⟩
  have h := Contour.integral_deriv_div_eq_log_sub_log (a := (1 / 2 : ℝ)) (b := 2)
    countable_empty hc.continuousOn (fun t _ ↦ hd t) (fun t _ ↦ hs t)
    (by simpa only [one_div] using hi)
  simp only [one_div, γ] at h
  rw [← one_div (2 : ℝ)] at h
  rw [h, sub_im, log_im, log_im]
  exact (abs_sub _ _).trans (by linarith [abs_arg_le_pi (γ 2), abs_arg_le_pi (γ (1 / 2))])

private theorem intervalIntegrable_and_abs_im_integral_riemannZeta_zero_terms_le
    {T : ℝ} {Z : Finset ℂ} (hZ : ∀ ρ ∈ Z, ρ.im ≠ T) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ ρ ∈ Z,
      ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (x + T * I - ρ)) volume (1 / 2) 2 ∧
    |(∫ x in (1 / 2 : ℝ)..2, ∑ ρ ∈ Z,
      ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (x + T * I - ρ)).im| ≤
        2 * π * ∑ ρ ∈ Z, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
  let K (ρ : ℂ) (x : ℝ) := ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (x + T * I - ρ)
  have hi (ρ : ℂ) (hρ : ρ ∈ Z) : IntervalIntegrable (K ρ) volume (1 / 2) 2 := by
    simpa only [K, div_eq_mul_inv] using
      (intervalIntegrable_and_abs_im_integral_horizontal_inv_sub_le (hZ ρ hρ)).1.const_mul
        ((analyticOrderAt riemannZeta ρ).toNat : ℂ)
  have hsum := IntervalIntegrable.sum Z hi
  refine ⟨?_, ?_⟩
  · have he : (fun x ↦ ∑ ρ ∈ Z, K ρ x) = ∑ ρ ∈ Z, K ρ := by
      funext x
      rw [Finset.sum_apply]
    exact he.symm ▸ hsum
  rw [intervalIntegral.integral_finsetSum hi, im_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
  have hn : (0 : ℝ) ≤ (analyticOrderAt riemannZeta ρ).toNat := Nat.cast_nonneg _
  simp only [K, div_eq_mul_inv, intervalIntegral.integral_const_mul, mul_im,
    natCast_re, natCast_im, zero_mul, add_zero, abs_mul, abs_of_nonneg hn]
  rw [mul_comm (2 * π)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegrable_and_abs_im_integral_horizontal_inv_sub_le (hZ ρ hρ)).2 hn

private theorem intervalIntegrable_horizontal_logDeriv_riemannZeta {T : ℝ} (hT : T ≠ 0)
    (hζ : ∀ x ∈ Icc (1 / 2 : ℝ) 2, riemannZeta (x + T * I) ≠ 0) :
    IntervalIntegrable (fun x : ℝ ↦ logDeriv riemannZeta (x + T * I)) volume (1 / 2) 2 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num)]
  intro x hx
  have hn₁ : (x + T * I : ℂ) ≠ 1 := by
    intro he
    exact hT (by simpa using congrArg im he)
  exact ((analyticOn_riemannZeta _ hn₁).logDeriv
    (hζ x hx)).continuousAt.comp_continuousWithinAt_of_eq
    (by fun_prop : ContinuousWithinAt (fun y : ℝ ↦ (y : ℂ) + T * I) (Icc (1 / 2) 2) x) rfl

private theorem exists_abs_im_horizontal_integral_logDeriv_riemannZeta_le :
    ∃ C ≥ (0 : ℝ), ∀ T : ℝ, T ≠ 0 →
      (∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) →
      |(∫ x in (1 / 2 : ℝ)..2, logDeriv riemannZeta (x + T * I)).im| ≤
        C * Real.log (|T| + 2) := by
  classical
  obtain ⟨A, hA⟩ := riemannZeta_logDeriv_window
  obtain ⟨B, hB, hmass⟩ := exists_sum_analyticOrderAt_riemannZetaZerosClosedBall_le 2 4
  refine ⟨(3 / 2) * max A 0 + 2 * π * B + 2 * π / Real.log 2, by positivity, ?_⟩
  intro T hT havoid
  let Z₀ := riemannZetaZerosClosedBall (2 + T * I) 4
  let Z := Z₀.filter fun z ↦ 0 < z.re ∧ z.re < 1 ∧ |z.im - T| ≤ 1 ∧ riemannZeta z = 0
  let γ (x : ℝ) : ℂ := x + T * I
  let F (x : ℝ) := logDeriv riemannZeta (γ x)
  let P (x : ℝ) := (γ x - 1)⁻¹
  let K (ρ : ℂ) (x : ℝ) := ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (γ x - ρ)
  let G (x : ℝ) := ∑ ρ ∈ Z, K ρ x
  have hn₁ (x : ℝ) : γ x ≠ 1 := fun he ↦ hT (by simpa [γ] using congrArg im he)
  have hnZ (ρ : ℂ) (hρ : ρ ∈ Z) : ρ.im ≠ T := by
    obtain ⟨_, h₀, _, _, hz⟩ := Finset.mem_filter.mp hρ
    exact near_zero_im_ne_height havoid h₀ hz
  have hζ (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 2) : riemannZeta (γ x) ≠ 0 := by
    by_cases h : x < 1
    · exact havoid x ⟨hx.1, h⟩
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa [γ] using le_of_not_gt h)
  have hiF := intervalIntegrable_horizontal_logDeriv_riemannZeta hT hζ
  have hrem : ‖∫ x in (1 / 2 : ℝ)..2, F x + P x - G x‖ ≤
      (3 / 2) * max A 0 * Real.log (|T| + 2) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := max A 0 * Real.log (|T| + 2)) (fun x hx ↦ ?_)).trans_eq (by norm_num; ring)
    have hx' := Ioc_subset_Icc_self (uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2) ▸ hx)
    have hx₁ : -1 ≤ x := by linarith [hx'.1]
    have h := hA (γ x) (by simpa [γ] using hx₁) (by simpa [γ] using hx'.2) (hn₁ x) (hζ x hx')
    have him : (γ x).im = T := by simp [γ]
    rw [him, finsum_window_eq_sum_riemannZetaZerosClosedBall T (fun ρ ↦ K ρ x),
      ← logDeriv_apply, one_div] at h
    have hlog : 0 ≤ Real.log (|T| + 2) := Real.log_nonneg (by linarith [abs_nonneg T])
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
  obtain ⟨hiP, hpole⟩ := intervalIntegrable_and_abs_im_integral_horizontal_inv_sub_le
    (ρ := 1) (by simpa using hT.symm)
  obtain ⟨hiG, hG⟩ := intervalIntegrable_and_abs_im_integral_riemannZeta_zero_terms_le hnZ
  have hsub : Z ⊆ Z₀ := Finset.filter_subset _ _
  have hmassZ := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ ↦ Nat.cast_nonneg _)).trans (hmass T)
  have hzeros := hG.trans (mul_le_mul_of_nonneg_left hmassZ (by positivity))
  rw [intervalIntegral.integral_sub (hiF.add hiP) hiG,
    intervalIntegral.integral_add hiF hiP] at hrem
  have hlog : 2 * π ≤ (2 * π / Real.log 2) * Real.log (|T| + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num)
      (by linarith [abs_nonneg T])) (by positivity)
  have hsum := (abs_im_le_norm _).trans hrem
  simp only [sub_im, add_im] at hsum
  rw [abs_le] at hsum hpole hzeros ⊢
  constructor <;> linarith [hsum.1, hsum.2, hpole.1, hpole.2, hzeros.1, hzeros.2]

/-- The argument of zeta has logarithmic growth at nonzero heights away from zero ordinates. -/
theorem exists_abs_riemannZetaS_le_log :
    ∃ C ≥ (0 : ℝ), ∀ T : ℝ, T ≠ 0 →
      (∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) →
      |riemannZetaS T| ≤ C * Real.log (|T| + 2) := by
  obtain ⟨C, hC, hhor⟩ := exists_abs_im_horizontal_integral_logDeriv_riemannZeta_le
  refine ⟨π⁻¹ * (4 / Real.log 2 + C), by positivity, ?_⟩
  intro T hT₀ havoid
  have hp := isPiecewiseC1On_riemannZetaSPath T
  have hc : ContinuousOn (fun t ↦ logDeriv riemannZeta (riemannZetaSPath T t)) [[0, 2]] := by
    intro t ht
    have ht₂ := (uIcc_of_le (zero_le_two : (0 : ℝ) ≤ 2) ▸ ht).2
    exact ((analyticOn_riemannZeta _ (riemannZetaSPath_ne_one hT₀ t)).logDeriv
      (riemannZeta_riemannZetaSPath_ne_zero havoid ht₂)).continuousAt.comp_continuousWithinAt
      (hp.continuousOn t ht)
  rw [riemannZetaS_def, integral_riemannZetaSPath_eq_vertical_sub_horizontal
    (hp.intervalIntegrable_deriv.smul_continuousOn hc), sub_im, abs_mul,
    abs_of_pos (inv_pos.mpr Real.pi_pos), mul_assoc]
  have hlog : 4 ≤ (4 / Real.log 2) * Real.log (|T| + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (by linarith [abs_nonneg T])) (by norm_num)
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (inv_nonneg.mpr Real.pi_pos.le)
  linarith [abs_im_vertical_integral_logDeriv_riemannZeta_le T, hhor T hT₀ havoid]

private theorem abs_zeroCountingFunction_sub_theta_le {C T : ℝ}
    (hbound : ∀ t : ℝ, t ≠ 0 →
      (∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + t * I) ≠ 0) →
      |riemannZetaS t| ≤ C * Real.log (|t| + 2)) (hT : 0 ≤ T) :
    |(riemannZetaData.zeroCountingFunction T : ℝ) - riemannSiegelTheta T / π - 1| ≤
      C * Real.log (T + 2) := by
  have hS := (tendsto_riemannZetaS_nhdsGT hT).abs
  have hne : T + 2 ≠ 0 := by linarith
  have hlog : ContinuousAt (fun t : ℝ ↦ C * Real.log (t + 2)) T :=
    continuousAt_const.mul ((continuousAt_id.add continuousAt_const).log hne)
  refine le_of_tendsto_of_tendsto hS
    (hlog.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [eventually_riemannZeta_ne_zero_on_half_strip_nhdsGT T, self_mem_nhdsWithin]
    with t ht htT
  have ht₀ := hT.trans_lt (mem_Ioi.mp htT)
  simpa only [abs_of_pos ht₀] using hbound t ht₀.ne' ht

/-- **The Riemann–von Mangoldt formula.** The number of zeros of the completed
Riemann zeta function with `0 ≤ Re ρ ≤ 1` and `0 < Im ρ ≤ T`, counted with multiplicity,
differs from `T/(2π) * log (T/(2πe))` by `O(log T)` for every `T ≥ 2`. -/
theorem riemannVonMangoldt :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      |(zeroCount completedRiemannZeta univ (Icc (0 : ℝ) 1 ×ℂ Ioc (0 : ℝ) T) : ℝ) -
        T / (2 * π) * Real.log (T / (2 * π * Real.exp 1))| ≤ C * Real.log T := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_riemannZetaS_le_log
  refine ⟨2 * C + (7 / 8 + 1 / (2 * π)) / Real.log 2, ?_⟩
  intro T hT
  have hT₀ : 0 < T := by linarith
  have hcount := abs_zeroCountingFunction_sub_theta_le hbound hT₀.le
  have hθ : |riemannSiegelTheta T / π + 1 -
      T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) - 7 / 8| ≤ 1 / (π * T) := by
    rw [riemannSiegelTheta_div_pi_add_one_sub_sub_eq, abs_div, abs_of_pos Real.pi_pos]
    calc
      _ ≤ (1 / T) / π :=
        div_le_div_of_nonneg_right (abs_riemannSiegelTheta_sub_le hT₀) Real.pi_pos.le
      _ = _ := by rw [div_div, mul_comm T]
  have hlog : Real.log (T + 2) ≤ 2 * Real.log T := by
    have h := Real.log_le_log (x := T + 2) (y := T ^ 2) (by positivity)
      (by nlinarith [sq_nonneg (T - 2)])
    simpa [Real.log_pow] using h
  have hconst : 7 / 8 + 1 / (π * T) ≤ (7 / 8 + 1 / (2 * π)) / Real.log 2 * Real.log T := by
    calc
      _ ≤ 7 / 8 + 1 / (2 * π) := by
        have hden : 2 * π ≤ π * T := by
          simpa only [mul_comm (2 : ℝ)] using mul_le_mul_of_nonneg_left hT Real.pi_pos.le
        exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hden) _
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hT) (by positivity)
  have hc := hcount.trans (mul_le_mul_of_nonneg_left hlog hC)
  rw [AnalyticLFunctionData.zeroCountingFunction_def, riemannZetaData_completed] at hc
  rw [abs_le] at hc hθ ⊢
  constructor <;> nlinarith [hc.1, hc.2, hθ.1, hθ.2]

end TauCeti.LFunctions
