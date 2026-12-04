/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Pfaff’s transformation

`Real.norm_div_sub_one_lt_one_of_lt_half` bounds the transformed argument.
`Complex.integral_eulerIntegrand_pfaff` reflects the variable in the Euler integral, and
`Complex.eulerIntegral_pfaff` gives the normalized identity.
`Complex.regularizedGaussHGFun_pfaff` transfers this identity to the Gauss series using
analyticity in its parameters.
-/

public section

open Set
open scoped Topology

/-- The real Pfaff argument belongs to the unit disc when `z < 1 / 2`. -/
theorem Real.norm_div_sub_one_lt_one_of_lt_half {z : ℝ} (hz : z < 1 / 2) : ‖z / (z - 1)‖ < 1 := by
  have hsub : z - 1 < 0 := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_neg hsub, div_lt_one (neg_pos.mpr hsub), abs_lt]
  constructor <;> linarith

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

end Complex
