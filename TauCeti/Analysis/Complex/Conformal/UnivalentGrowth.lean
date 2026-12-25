/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.LogDeriv

import TauCeti.Analysis.Complex.Conformal.Bieberbach
import TauCeti.Analysis.Complex.Conformal.AffineDisc
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.PreSchwarzian
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# A coarse growth bound for univalent functions

This file proves a coarse bound on `‖f'‖` on compact subdiscs of a disc `ball c R` for univalent
holomorphic functions. For `ρ < R`, every injective holomorphic `f : ball c R → ℂ`
satisfies
`‖f' z‖ ≤ ‖f' c‖ * exp (t * ((4 + 2 t) / (1 - t²)))` on `closedBall c ρ`, where `t = ρ / R`
`DifferentiableOn.norm_deriv_le_mul_exp_of_injOn`. Integrating this derivative bound along segments
gives the compact-subset growth estimates
`DifferentiableOn.norm_sub_le_mul_norm_deriv_of_injOn` and
`TauCeti.exists_norm_sub_le_mul_norm_deriv_of_injOn`. These are coarse estimates compared with the
classical distortion theorem and are translation-invariant: no normalization `f c = 0` is required.
The unit disc is the case `c = 0`, `R = 1`. The derivative and growth bounds give compact-subdisc
estimates for a family of univalent maps, the local-boundedness input to normality arguments
(Montel's theorem), while the growth bound controls `‖f z - f c‖` in terms of the normalization
`‖f' c‖` at the centre `c`.

The proof uses Bieberbach's second coefficient bound in its scale-invariant form
(`TauCeti.mul_norm_iteratedDeriv_two_le_four_mul_norm_deriv_of_injOn`) to obtain the pre-Schwarzian
estimate
`‖(R² - (z - c) * conj (z - c)) * logDeriv (deriv f) z - 2 * conj (z - c)‖ ≤ 4 R` for any
univalent `f` on `ball c R`. This is done by pulling `f` back to the unit disc
(`DifferentiableOn.comp_affine_ball`, `Set.InjOn.comp_affine_ball`), precomposing with the disc
automorphism sending `0` to `(z - c) / R` (`DifferentiableOn.comp_unitDiscMoebiusFormula`,
`Set.InjOn.comp_unitDiscMoebiusFormula`), and applying the coefficient bound to the resulting map.
A holomorphic logarithm of `f'` on `ball c R`, together with the mean value inequality on the
convex closed disc `closedBall c ρ`, then bounds `‖f' z‖` by
`‖f' c‖ * exp (t * ((4 + 2 t) / (1 - t²)))` on `closedBall c ρ`. The same mean value inequality
bounds `‖f z - f c‖`, so no normalization of `f` is needed.

## Main declarations

* `DifferentiableOn.norm_sq_sub_mul_conj_mul_logDeriv_deriv_sub_le_four_mul_of_injOn`: for univalent
  holomorphic `f` on `ball c R` and `z` in that ball,
  `‖(R² - (z - c) * conj (z - c)) * logDeriv (deriv f) z - 2 * conj (z - c)‖ ≤ 4 R`; the unit
  disc is the case `c = 0`, `R = 1`.
* `DifferentiableOn.norm_deriv_le_mul_exp_of_injOn`: for univalent holomorphic `f` on `ball c R` and
  `ρ < R`, `‖f' z‖ ≤ ‖f' c‖ * exp (t * ((4 + 2 t) / (1 - t²)))` on `closedBall c ρ`, where
  `t = ρ / R`.
* `DifferentiableOn.norm_sub_le_mul_norm_deriv_of_injOn`: for univalent holomorphic `f` on `ball c R`
  and `ρ < R`, `‖f z - f c‖ ≤ ρ * exp (t * ((4 + 2 t) / (1 - t²))) * ‖deriv f c‖` on
  `closedBall c ρ`, where `t = ρ / R`.
* `TauCeti.exists_norm_sub_le_mul_norm_deriv_of_injOn`: for every `ρ < R` there is
  `C(ρ) ≥ 0` such that every injective holomorphic `f` on `ball c R` satisfies
  `‖f z - f c‖ ≤ C(ρ) * ‖deriv f c‖` on `closedBall c ρ`.

## References

* P. L. Duren, *Univalent Functions*, Grundlehren der mathematischen Wissenschaften 259, Springer,
  1983, §2.3 (Theorems 2.4–2.5, the Koebe distortion theorem).
* Ch. Pommerenke, *Univalent Functions*, Vandenhoeck & Ruprecht, 1975, Chapter 2.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real Topology

namespace TauCeti

/-- **Pre-Schwarzian estimate from Bieberbach's second coefficient bound on the unit disc.** For
univalent holomorphic `F` on the unit disc and `z` in the disc,
`‖(1 - z * conj z) * logDeriv (deriv F) z - 2 * conj z‖ ≤ 4`. -/
private lemma norm_one_sub_mul_conj_mul_logDeriv_deriv_sub_le_four_of_injOn_unitDisc
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hinj : Set.InjOn F (Metric.ball 0 1)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖(1 - z * conj z) * logDeriv (deriv F) z - 2 * conj z‖ ≤ 4 := by
  intro z hz
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 1) := hF.analyticOnNhd hball
  let K : ℂ := 1 - z * conj z
  have hK_ne : K ≠ 0 := by
    have h := one_sub_conj_mul_ne_zero_of_mem_ball hz hz
    simpa [K, mul_comm] using h
  -- The composite `h = F ∘ M` is univalent, where `M w = (w + z) / (1 + conj z * w)`.
  let g : ℂ → ℂ := fun w => (w + z) / (1 + conj z * w)
  let h : ℂ → ℂ := F ∘ g
  have hg0 : g 0 = z := by simp [g]
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
    simpa [h, g, Function.comp_def] using hF.comp_unitDiscMoebiusFormula hz
  have hh_inj : Set.InjOn h (Metric.ball 0 1) := by
    simpa [h, g, Function.comp_def] using hinj.comp_unitDiscMoebiusFormula hz
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hh_deriv_ne : deriv h 0 ≠ 0 :=
    deriv_ne_zero_of_injOn hh_diff hball hh_inj h0ball
  have hF_deriv_ne : deriv F z ≠ 0 :=
    deriv_ne_zero_of_injOn hF hball hinj hz
  -- Apply the scale-invariant coefficient bound to `h`, then divide by `deriv h 0`.
  have hbieb : ‖iteratedDeriv 2 h 0‖ ≤ 4 * ‖deriv h 0‖ := by
    simpa using
      mul_norm_iteratedDeriv_two_le_four_mul_norm_deriv_of_injOn (c := 0) (R := 1) zero_lt_one
        hh_diff hh_inj
  have hlog_norm : ‖logDeriv (deriv h) 0‖ ≤ 4 := by
    have hiter : iteratedDeriv 2 h 0 = deriv (deriv h) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hlog : logDeriv (deriv h) 0 = iteratedDeriv 2 h 0 / deriv h 0 := by
      rw [logDeriv_apply, hiter]
    rw [hlog, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hh_deriv_ne)).mpr hbieb
  -- The pre-Schwarzian chain rule for `h = F ∘ g` at `0`.
  have hg_an : AnalyticAt ℂ g 0 := by
    have hnum : AnalyticAt ℂ (fun w : ℂ => w + z) 0 := analyticAt_id.add analyticAt_const
    have hden : AnalyticAt ℂ (fun w : ℂ => 1 + conj z * w) 0 :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact hnum.div hden (by norm_num)
  have hg_deriv : deriv g 0 = K := by
    have h := hasDerivAt_mul_add_div_mul_add (k := (1 : ℂ)) (l := z) (m := conj z) (n := 1)
      (z := 0) (by norm_num)
    have heq : g = fun w : ℂ => (1 * w + z) / (conj z * w + 1) := by
      funext w
      simp [g, add_comm]
    rw [heq, h.deriv]
    simp [K]
  have hg_second : deriv (deriv g) 0 = -2 * conj z * K := by
    have h := hasDerivAt_deriv_mul_add_div_mul_add (k := (1 : ℂ)) (l := z) (m := conj z) (n := 1)
      (z := 0) (by norm_num)
    have heq : g = fun w : ℂ => (1 * w + z) / (conj z * w + 1) := by
      funext w
      simp [g, add_comm]
    rw [← heq] at h
    rw [h.deriv]
    simp [K]
  have hg_logDeriv : logDeriv (deriv g) 0 = -2 * conj z := by
    rw [logDeriv_apply, hg_second, hg_deriv]
    field_simp [hK_ne]
  have hchain : logDeriv (deriv h) 0 = logDeriv (deriv F) z * K + -(2 * conj z) := by
    have hcomp := logDeriv_deriv_comp (f := F) (g := g) (z := 0)
      (by simpa [hg0] using hF_an z hz) hg_an (by simpa [hg0] using hF_deriv_ne)
    simpa [h, hg0, hg_deriv, hg_logDeriv] using hcomp
  have hmain : ‖logDeriv (deriv F) z * K + -(2 * conj z)‖ ≤ 4 := by
    rw [← hchain]
    exact hlog_norm
  simpa [K, mul_comm, sub_eq_add_neg] using hmain

/-- **Pre-Schwarzian estimate from Bieberbach's second coefficient bound.** For univalent
holomorphic `f` on a disc `ball c R` and `z` in that disc,
`‖(R ^ 2 - (z - c) * conj (z - c)) * logDeriv (deriv f) z - 2 * conj (z - c)‖ ≤ 4 * R`.
The unit-disc case is `c = 0`, `R = 1`. -/
theorem _root_.DifferentiableOn.norm_sq_sub_mul_conj_mul_logDeriv_deriv_sub_le_four_mul_of_injOn
    {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hinj : Set.InjOn f (Metric.ball c R)) :
    ∀ z ∈ Metric.ball c R,
      ‖(R ^ 2 - (z - c) * conj (z - c)) * logDeriv (deriv f) z - 2 * conj (z - c)‖ ≤ 4 * R := by
  intro z hz
  have hz_norm : ‖z - c‖ < R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg (z - c)) hz_norm
  let F : ℂ → ℂ := fun w => f (c + (R : ℂ) * w)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    simpa [F] using hf.comp_affine_ball hR
  have hF_inj : Set.InjOn F (Metric.ball 0 1) := by
    simpa [F] using hinj.comp_affine_ball hR
  set w : ℂ := (z - c) / (R : ℂ) with hw_def
  have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hw_def, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
    exact (div_lt_one hR).mpr hz_norm
  have hzb : c + (R : ℂ) * w = z := by
    rw [hw_def, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne'), add_sub_cancel]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hf_deriv_ne : deriv f z ≠ 0 := deriv_ne_zero_of_injOn hf isOpen_ball hinj hz
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball c R) := hf.analyticOnNhd isOpen_ball
  have hconj_w : conj w = conj (z - c) / (R : ℂ) := by
    rw [hw_def, map_div₀, Complex.conj_ofReal]
  have h1w : 1 - w * conj w =
      ((R : ℂ) ^ 2 - (z - c) * conj (z - c)) / (R : ℂ) ^ 2 := by
    rw [hw_def, hconj_w]
    field_simp [hRne]
  have hlog : logDeriv (deriv F) w = (R : ℂ) * logDeriv (deriv f) z := by
    let g : ℂ → ℂ := fun x => c + (R : ℂ) * x
    have hg_an : AnalyticAt ℂ g w := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hg_deriv_fun : deriv g = fun _ => (R : ℂ) := by
      funext x
      simp [g]
    have hg_deriv : deriv g w = (R : ℂ) := congrFun hg_deriv_fun w
    have hlog_g : logDeriv (deriv g) w = 0 := by
      rw [logDeriv_apply, hg_deriv_fun]
      simp
    have hcomp := logDeriv_deriv_comp (f := f) (g := g) (z := w)
      (by simpa [g, hzb] using hf_an z hz) hg_an (by simpa [g, hzb] using hf_deriv_ne)
    simpa [F, g, Function.comp_def, hzb, hg_deriv, hlog_g, mul_comm] using hcomp
  have hpre := norm_one_sub_mul_conj_mul_logDeriv_deriv_sub_le_four_of_injOn_unitDisc
    hF_diff hF_inj w hw
  have hEq : (1 - w * conj w) * logDeriv (deriv F) w - 2 * conj w =
      (((R : ℂ) ^ 2 - (z - c) * conj (z - c)) * logDeriv (deriv f) z - 2 * conj (z - c)) /
        (R : ℂ) := by
    rw [h1w, hlog, hconj_w]
    field_simp [hRne]
  rw [hEq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hpre
  have hpre' := (div_le_iff₀ hR).mp hpre
  simpa [Complex.ofReal_pow] using hpre'

/-- Pointwise pre-Schwarzian bound in terms of the distance to the centre `c`. -/
private lemma norm_logDeriv_deriv_le {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hinj : Set.InjOn f (Metric.ball c R)) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    ‖logDeriv (deriv f) w‖ ≤ (4 * R + 2 * ‖w - c‖) / (R ^ 2 - ‖w - c‖ ^ 2) := by
  have hw_norm_lt : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg (w - c)) hw_norm_lt
  have hden_pos : 0 < R ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c), hR]
  have hpre := hf.norm_sq_sub_mul_conj_mul_logDeriv_deriv_sub_le_four_mul_of_injOn hinj w hw
  have hA : (w - c) * conj (w - c) = ((‖w - c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hKnorm : ‖R ^ 2 - (w - c) * conj (w - c)‖ = R ^ 2 - ‖w - c‖ ^ 2 := by
    rw [hA, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hden_pos]
  have hKa : ‖(R ^ 2 - (w - c) * conj (w - c)) * logDeriv (deriv f) w‖ ≤
      4 * R + 2 * ‖w - c‖ := by
    calc
      ‖(R ^ 2 - (w - c) * conj (w - c)) * logDeriv (deriv f) w‖
          = ‖((R ^ 2 - (w - c) * conj (w - c)) * logDeriv (deriv f) w - 2 * conj (w - c)) +
              2 * conj (w - c)‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖(R ^ 2 - (w - c) * conj (w - c)) * logDeriv (deriv f) w - 2 * conj (w - c)‖ +
            ‖2 * conj (w - c)‖ := norm_add_le _ _
      _ ≤ 4 * R + 2 * ‖w - c‖ := by
          have h2 : ‖2 * conj (w - c)‖ = 2 * ‖w - c‖ := by
            rw [norm_mul, Complex.norm_conj]
            norm_num
          rw [h2]
          linarith
  have hnormA : (R ^ 2 - ‖w - c‖ ^ 2) * ‖logDeriv (deriv f) w‖ ≤ 4 * R + 2 * ‖w - c‖ := by
    rw [← hKnorm, ← norm_mul]
    exact hKa
  rw [le_div_iff₀ hden_pos]
  linarith

/-- On a compact subdisc of radius `ρ < R`, the pre-Schwarzian derivative `logDeriv (deriv f)`
of a univalent function is bounded by `(4 R + 2 ρ) / (R² - ρ²)`. This is the monotonicity of
`d ↦ (4 R + 2 d) / (R² - d²)` together with the pointwise pre-Schwarzian bound. -/
private lemma norm_logDeriv_deriv_le_of_mem_closedBall {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hinj : Set.InjOn f (Metric.ball c R))
    {ρ : ℝ} (hρR : ρ < R) :
    ∀ w ∈ Metric.closedBall c ρ,
      ‖logDeriv (deriv f) w‖ ≤ (4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2) := by
  intro w hw
  have hw_le : ‖w - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hρ0 : 0 ≤ ρ := (norm_nonneg (w - c)).trans hw_le
  have hR : 0 < R := lt_of_le_of_lt hρ0 hρR
  have hw_lt : ‖w - c‖ < R := lt_of_le_of_lt hw_le hρR
  have hw_ball : w ∈ Metric.ball c R := by rw [Metric.mem_ball, dist_eq_norm]; exact hw_lt
  have hden_w : 0 < R ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c), hR]
  have hden_ρ : 0 < R ^ 2 - ρ ^ 2 := by nlinarith [hρ0, hR]
  have hbase := norm_logDeriv_deriv_le hf hinj hw_ball
  refine hbase.trans ?_
  rw [div_le_div_iff₀ hden_w hden_ρ]
  have hdiff : (4 * R + 2 * ρ) * (R ^ 2 - ‖w - c‖ ^ 2) -
      (4 * R + 2 * ‖w - c‖) * (R ^ 2 - ρ ^ 2) =
      (ρ - ‖w - c‖) * (4 * R * (ρ + ‖w - c‖) + 2 * R ^ 2 + 2 * ρ * ‖w - c‖) := by ring
  have hfac : 0 ≤ 4 * R * (ρ + ‖w - c‖) + 2 * R ^ 2 + 2 * ρ * ‖w - c‖ := by
    nlinarith [norm_nonneg (w - c), hρ0, hR]
  have hprod : 0 ≤ (4 * R + 2 * ρ) * (R ^ 2 - ‖w - c‖ ^ 2) -
      (4 * R + 2 * ‖w - c‖) * (R ^ 2 - ρ ^ 2) := by
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hw_le) hfac
  linarith

/-- **Derivative growth on a compact subdisc.** If `f` is injective and holomorphic on `ball c R`
and `ρ < R`, then
`‖f' z‖ ≤ ‖f' c‖ * exp (t * ((4 + 2 t) / (1 - t²)))` for every `z ∈ closedBall c ρ`, where
`t = ρ / R`. The unit-disc case is `c = 0`, `R = 1`. -/
theorem _root_.DifferentiableOn.norm_deriv_le_mul_exp_of_injOn {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hinj : Set.InjOn f (Metric.ball c R))
    {ρ : ℝ} (hρR : ρ < R) :
    ∀ z ∈ Metric.closedBall c ρ,
      ‖deriv f z‖ ≤ ‖deriv f c‖ *
        Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))) := by
  intro z hz
  have hz_le : ‖z - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hρ0 : 0 ≤ ρ := (norm_nonneg (z - c)).trans hz_le
  have hR : 0 < R := lt_of_le_of_lt hρ0 hρR
  have hcball : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball c R) := hf.analyticOnNhd isOpen_ball
  have hderiv_ne : ∀ w ∈ Metric.ball c R, deriv f w ≠ 0 := fun w hw =>
    deriv_ne_zero_of_injOn hf isOpen_ball hinj hw
  -- A holomorphic logarithm `L` of `f'` on `ball c R`, with `L c = log (f' c)`.
  obtain ⟨L, hL_an, -, hL_exp⟩ :=
    hf_an.deriv.exists_eqOn_exp_comp_ball hderiv_ne (Complex.exp_log (hderiv_ne c hcball))
  have hpoint := norm_logDeriv_deriv_le_of_mem_closedBall hf hinj hρR
  have hL_deriv_bound : ∀ w ∈ Metric.closedBall c ρ,
      ‖deriv L w‖ ≤ (4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2) := by
    intro w hw
    have hw_le : ‖w - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hw_ball : w ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hw_le hρR
    rw [deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hL_an.differentiableOn hL_exp hw_ball]
    exact hpoint w hw
  have hL_diff : ∀ w ∈ Metric.closedBall c ρ, DifferentiableAt ℂ L w :=
    fun w hw => (hL_an w (Metric.closedBall_subset_ball hρR hw)).differentiableAt
  have hbound := (_root_.convex_closedBall c ρ).norm_le_mul_exp_of_eqOn_exp_comp
    (Metric.mem_closedBall_self hρ0) hz hL_diff
    (hL_exp.mono (Metric.closedBall_subset_ball hρR)) hL_deriv_bound
  have hz_le : ‖z - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hden : R ^ 2 - ρ ^ 2 ≠ 0 := by
    have hpos : 0 < R ^ 2 - ρ ^ 2 := by nlinarith [hρ0, hR, hρR]
    exact hpos.ne'
  have hM_nonneg : 0 ≤ (4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2) := by
    have hpos : 0 < R ^ 2 - ρ ^ 2 := by nlinarith [hρ0, hR, hρR]
    exact div_nonneg (by nlinarith [hρ0, hR]) hpos.le
  have hdist : ((4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2)) * ‖z - c‖ ≤
      ((4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2)) * ρ :=
    mul_le_mul_of_nonneg_left hz_le hM_nonneg
  have hexp_le : Real.exp (((4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2)) * ‖z - c‖) ≤
      Real.exp (((4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2)) * ρ) := Real.exp_le_exp.mpr hdist
  have hM : ((4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2)) * ρ =
      (ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2)) := by
    field_simp [hR.ne', hden]
  calc
    ‖deriv f z‖ ≤ ‖deriv f c‖ *
        Real.exp (((4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2)) * ‖z - c‖) := hbound
    _ ≤ ‖deriv f c‖ * Real.exp (((4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2)) * ρ) :=
      mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
    _ = ‖deriv f c‖ *
        Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))) := by rw [hM]

/-- **Coarse growth bound for univalent functions on a disc, with explicit constant.** For `ρ < R`,
every injective holomorphic `f : ball c R → ℂ` satisfies
`‖f z - f c‖ ≤ ρ * exp (t * ((4 + 2 t) / (1 - t²))) * ‖deriv f c‖` for all
`z ∈ closedBall c ρ`, where `t = ρ / R`. This is a growth estimate and is translation-invariant:
no normalization `f c = 0` is required. The unit-disc case is `c = 0`, `R = 1`. -/
theorem _root_.DifferentiableOn.norm_sub_le_mul_norm_deriv_of_injOn {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hinj : Set.InjOn f (Metric.ball c R))
    {ρ : ℝ} (hρR : ρ < R) {z : ℂ} (hz : z ∈ Metric.closedBall c ρ) :
    ‖f z - f c‖ ≤
      ρ * Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))) * ‖deriv f c‖ := by
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball c R) := hf.analyticOnNhd isOpen_ball
  have hbound := hf.norm_deriv_le_mul_exp_of_injOn hinj hρR
  have hz_le : ‖z - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hρ0 : 0 ≤ ρ := (norm_nonneg (z - c)).trans hz_le
  have hC_nonneg : 0 ≤ ‖deriv f c‖ *
      Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))) :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hconv := (_root_.convex_closedBall c ρ).norm_image_sub_le_of_norm_deriv_le
    (C := ‖deriv f c‖ * Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))))
    (f := f) (fun w hw => (hf_an w (closedBall_subset_ball hρR hw)).differentiableAt) hbound
    (Metric.mem_closedBall_self hρ0) hz
  calc
    ‖f z - f c‖ ≤
        (‖deriv f c‖ * Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2)))) * ‖z - c‖ :=
      hconv
    _ ≤ (‖deriv f c‖ * Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2)))) * ρ :=
      mul_le_mul_of_nonneg_left hz_le hC_nonneg
    _ = ρ * Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))) * ‖deriv f c‖ := by
      ring

/-- **Coarse growth bound for univalent functions on a disc.** For every `ρ < R`
there is `C(ρ) ≥ 0` such that every injective holomorphic `f` on `ball c R` satisfies
`‖f z - f c‖ ≤ C(ρ) ‖deriv f c‖` for all `z ∈ closedBall c ρ`. This is a growth estimate and is
translation-invariant: no normalization `f c = 0` is required. The unit-disc case is `c = 0`,
`R = 1`. -/
theorem exists_norm_sub_le_mul_norm_deriv_of_injOn {c : ℂ} {R : ℝ} :
    ∀ ρ : ℝ, ρ < R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball c R) →
        Set.InjOn f (Metric.ball c R) →
        ∀ z ∈ Metric.closedBall c ρ, ‖f z - f c‖ ≤ C * ‖deriv f c‖ := by
  intro ρ hρR
  by_cases hρ0 : 0 ≤ ρ
  · refine ⟨ρ * Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))),
      mul_nonneg hρ0 (Real.exp_pos _).le, fun f hf hinj z hz => ?_⟩
    exact hf.norm_sub_le_mul_norm_deriv_of_injOn hinj hρR hz
  · refine ⟨0, le_rfl, fun f _ _ z hz => ?_⟩
    exfalso
    have hz' : ‖z - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    linarith [norm_nonneg (z - c)]

end TauCeti

end

end
