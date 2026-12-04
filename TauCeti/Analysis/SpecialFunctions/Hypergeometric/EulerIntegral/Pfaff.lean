/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Barnes.Continuation
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Pfaff’s transformation

`Complex.integral_eulerIntegrand_pfaff` reflects the variable in the Euler integral, and
`Complex.eulerIntegral_pfaff` gives the normalized identity.
`Complex.regularizedGaussHGFun_pfaff` transfers this identity to the Gauss series using
analyticity in its parameters.
`Complex.mellinBarnesRegularizedGaussHGFun_eq_pfaff` continues the identity to the left half-plane.
-/

public section

open Filter Set
open scoped Topology

namespace Complex

/-- Reflection of the unnormalized Euler integral gives Pfaff’s transformation
(DLMF 15.8.1) for a real argument below the branch cut. -/
theorem integral_eulerIntegrand_pfaff (a b c : ℂ) {z : ℝ} (hz : z < 1) :
    (∫ t : ℝ in 0..1, (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) *
      (1 - (z : ℂ) * t) ^ (-a)) =
      (1 - (z : ℂ)) ^ (-a) *
        ∫ t : ℝ in 0..1, (t : ℂ) ^ (c - b - 1) * (1 - (t : ℂ)) ^ (b - 1) *
          (1 - ((z / (z - 1) : ℝ) : ℂ) * t) ^ (-a) := by
  let w : ℝ := z / (z - 1)
  let f (t : ℝ) : ℂ :=
    (t : ℂ) ^ (c - b - 1) * (1 - (t : ℂ)) ^ (b - 1) * (1 - (w : ℂ) * t) ^ (-a)
  have hsub : (∫ t : ℝ in 0..1, f (1 - t)) = ∫ t : ℝ in 0..1, f t := by
    simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left f
      (a := 0) (b := 1) 1
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have hfactor : 1 - z * t = (1 - z) * (1 - w * (1 - t)) := by
    dsimp only [w]
    have hn : z - 1 ≠ 0 := ne_of_lt (sub_neg.mpr hz)
    field
  have hpow : (1 - (z : ℂ) * t) ^ (-a) =
      (1 - (z : ℂ)) ^ (-a) * (1 - (w : ℂ) * (1 - (t : ℂ))) ^ (-a) := by
    have h := congrArg (fun x : ℝ => (x : ℂ) ^ (-a)) hfactor
    rw [ofReal_mul, ofReal_mul_cpow (sub_pos.mpr hz).le] at h
    simpa only [ofReal_sub, ofReal_one, ofReal_mul] using h
  simp only [f, ofReal_sub, ofReal_one, sub_sub_cancel, hpow]
  ring

/-- Pfaff’s transformation (DLMF 15.8.1) for the normalized Euler integral at a real
argument below the branch cut. -/
theorem eulerIntegral_pfaff (a b c : ℂ) {z : ℝ} (hz : z < 1) :
    eulerIntegral a b c (z : ℂ) =
      (1 - (z : ℂ)) ^ (-a) * eulerIntegral a (c - b) c ((z : ℂ) / ((z : ℂ) - 1)) := by
  have hc : c - (c - b) = b := by ring
  have hPfaff := integral_eulerIntegrand_pfaff a b c hz
  simp only [ofReal_div, ofReal_sub, ofReal_one] at hPfaff
  -- Reflection exchanges the two Gamma factors in the normalization.
  rw [eulerIntegral_def, eulerIntegral_def, hc, hPfaff,
    mul_comm (Gamma (c - b)) (Gamma b), mul_left_comm]

/-- Pfaff’s transformation (DLMF 15.8.1) for the regularized Gauss series at a real
argument when both series arguments lie in the open unit disc. -/
theorem regularizedGaussHGFun_pfaff (a b c : ℂ) {z : ℝ} (hz : ‖z‖ < 1)
    (hw : ‖z / (z - 1)‖ < 1) :
    regularizedGaussHGFun a b c (z : ℂ) =
      (1 - (z : ℂ)) ^ (-a) *
        regularizedGaussHGFun a (c - b) c ((z : ℂ) / ((z : ℂ) - 1)) := by
  let w : ℂ := (z : ℂ) / ((z : ℂ) - 1)
  have hzC : ‖(z : ℂ)‖ < 1 := by simpa only [norm_real] using hz
  have hwC : ‖w‖ < 1 := by
    simpa only [w, ← ofReal_one, ← ofReal_sub, ← ofReal_div, norm_real] using hw
  have h₁ : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => regularizedGaussHGFun a p.1 p.2 z) univ :=
    fun _ _ => analyticAt_const.regularizedGaussHGFun analyticAt_fst analyticAt_snd
      analyticAt_const hzC
  have h₂ : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => (1 - (z : ℂ)) ^ (-a) *
      regularizedGaussHGFun a (p.2 - p.1) p.2 w) univ :=
    fun _ _ => analyticAt_const.mul (analyticAt_const.regularizedGaussHGFun
      (analyticAt_snd.sub analyticAt_fst) analyticAt_snd analyticAt_const hwC)
  -- The Euler convergence region contains a neighborhood of the parameter pair (1, 2).
  have hpos : ∀ᶠ p : ℂ × ℂ in 𝓝 (1, 2), 0 < p.1.re ∧ p.1.re < p.2.re := by
    apply ((isOpen_lt continuous_const (continuous_re.comp continuous_fst)).inter
      (isOpen_lt (continuous_re.comp continuous_fst) (continuous_re.comp continuous_snd))).mem_nhds
    norm_num
  have heq := h₁.eq_of_eventuallyEq h₂ (hpos.mono fun p hp => by
    have hcb : 0 < (p.2 - p.1).re := by rw [sub_re]; exact sub_pos.mpr hp.2
    have hbc : (p.2 - p.1).re < p.2.re := by rw [sub_re]; linarith [hp.1]
    simpa only [regularizedGaussHGFun_eq_eulerIntegral a hp.1 hp.2 hzC,
      regularizedGaussHGFun_eq_eulerIntegral a hcb hbc hwC] using
      eulerIntegral_pfaff a p.1 p.2 (abs_lt.mp (Real.norm_eq_abs z ▸ hz)).2)
  exact congrFun heq (b, c)

/-- Pfaff’s transformation (DLMF 15.8.1) for the regularized Barnes continuation in the
left half-plane, away from the upper-parameter Gamma poles. -/
theorem mellinBarnesRegularizedGaussHGFun_eq_pfaff {a b : ℂ} (c : ℂ) {z : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hz : z.re < 0) :
    mellinBarnesRegularizedGaussHGFun a b c z =
      (1 - z) ^ (-a) * regularizedGaussHGFun a (c - b) c (z / (z - 1)) := by
  let U : Set ℂ := {w | w.re < 0}
  have hslit {w : ℂ} (hw : w.re < 0) : -w ∈ slitPlane :=
    .inl (by simpa only [neg_re, neg_pos] using hw)
  have hF : AnalyticOnNhd ℂ (mellinBarnesRegularizedGaussHGFun a b c) U :=
    fun w hw => analyticAt_const.mellinBarnesRegularizedGaussHGFun
      analyticAt_const analyticAt_const analyticAt_id ha hb (hslit hw)
  have hG : DifferentiableOn ℂ (fun w : ℂ => (1 - w) ^ (-a) *
      regularizedGaussHGFun a (c - b) c (w / (w - 1))) U := by
    intro w (hw : w.re < 0)
    have hne : w ≠ 1 := by rintro rfl; norm_num at hw
    have hp : 1 - w ∈ slitPlane := .inl (by rw [sub_re, one_re]; linarith)
    have hnorm := norm_div_sub_one_lt_one_of_re_lt_half (z := w) (by linarith)
    have hbase : DifferentiableAt ℂ (fun x : ℂ => 1 - x) w := by fun_prop
    exact (hbase.cpow_const hp).differentiableWithinAt.mul
      ((analyticAt_const.regularizedGaussHGFun analyticAt_const analyticAt_const
        (analyticAt_id.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hne))
        hnorm).differentiableAt.differentiableWithinAt)
  refine hF.differentiableOn.eqOn_of_frequently_ofReal_eq hG
    (isOpen_lt continuous_re continuous_const) (convex_halfSpace_re_lt 0).isPreconnected
    (t₀ := (-1 / 2 : ℝ)) (by norm_num [U]) ?_ hz
  have hI : ∀ᶠ x : ℝ in 𝓝 (-1 / 2), x ∈ Ioo (-1 : ℝ) 0 :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  refine (eventually_nhdsWithin_of_eventually_nhds (hI.mono fun x hx => ?_)).frequently
  have hx₁ : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_neg hx.2]; linarith [hx.1]
  have hwC := norm_div_sub_one_lt_one_of_re_lt_half (z := (x : ℂ))
    (by rw [ofReal_re]; linarith [hx.2])
  have hw : ‖x / (x - 1)‖ < 1 := by
    simpa only [← ofReal_one, ← ofReal_sub, ← ofReal_div, norm_real] using hwC
  rw [← regularizedGaussHGFun_eq_mellinBarnesRegularizedGaussHGFun c ha hb
    (by simpa only [norm_real] using hx₁) (hslit (by rw [ofReal_re]; exact hx.2))]
  exact regularizedGaussHGFun_pfaff a b c hx₁ hw

end Complex
