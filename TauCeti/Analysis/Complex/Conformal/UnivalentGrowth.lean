/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import TauCeti.Analysis.Complex.Conformal.Bieberbach
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# A coarse growth bound for univalent functions

This file proves a coarse bound on `‖f'‖` on compact subdiscs of a disc `ball c R` for univalent
holomorphic functions. For `0 < R` and `ρ < R`, every injective holomorphic `f : ball c R → ℂ`
satisfies
`‖f' z‖ ≤ ‖f' c‖ * exp (t * ((4 + 2 t) / (1 - t²)))` on `closedBall c ρ`, where `t = ρ / R`
(`TauCeti.norm_deriv_le_mul_exp_of_injOn`). Integrating this derivative bound along segments gives
the compact-subset growth estimates `TauCeti.norm_sub_le_mul_norm_deriv_of_injOn` and
`TauCeti.exists_norm_sub_le_mul_norm_deriv_of_injOn`. These are coarse estimates compared with the
classical distortion theorem and are translation-invariant: no normalization `F c = 0` is required.
The unit disc is the case `c = 0`, `R = 1`. The derivative and growth bounds give compact-subdisc
estimates for a family of univalent maps, the local-boundedness input to normality arguments
(Montel's theorem), while the growth bound controls `‖F z - F c‖` in terms of the normalization
`‖F' c‖` at the centre `c`.

The proof uses Bieberbach's second coefficient bound in its scale-invariant form
(`TauCeti.mul_norm_iteratedDeriv_two_le_four_mul_norm_deriv_of_injOn`) to obtain the pre-Schwarzian
estimate
`‖(R² - (z - c) * conj (z - c)) * logDeriv (deriv f) z - 2 * conj (z - c)‖ ≤ 4 R` for any
univalent `f` on `ball c R`. This is done by pulling `f` back to the unit disc
(`TauCeti.comp_affine_differentiableOn_and_injOn`), precomposing with the disc automorphism
sending `0` to `(z - c) / R`, and applying the coefficient bound to the resulting map. A
holomorphic logarithm of `f'` on `ball c R`, together with the mean value inequality on the
convex closed disc `closedBall c ρ`, then bounds `‖f' z‖` by
`‖f' c‖ * exp (t * ((4 + 2 t) / (1 - t²)))` on `closedBall c ρ`. The same mean value inequality
bounds `‖F z - F c‖`, so no normalization of `F` is needed.

## Main declarations

* `TauCeti.norm_sq_sub_mul_conj_mul_logDeriv_deriv_sub_le_four_mul_of_injOn`: for univalent
  holomorphic `f` on `ball c R` (`0 < R`) and `z` in that ball,
  `‖(R² - (z - c) * conj (z - c)) * logDeriv (deriv f) z - 2 * conj (z - c)‖ ≤ 4 R`; the unit
  disc is the case `c = 0`, `R = 1`.
* `TauCeti.norm_deriv_le_mul_exp_of_injOn`: for univalent holomorphic `f` on `ball c R`, `0 < R`
  and `ρ < R`, `‖f' z‖ ≤ ‖f' c‖ * exp (t * ((4 + 2 t) / (1 - t²)))` on `closedBall c ρ`, where
  `t = ρ / R`.
* `TauCeti.norm_sub_le_mul_norm_deriv_of_injOn`: for univalent holomorphic `F` on `ball c R`,
  `0 < R` and `ρ < R`, `‖F z - F c‖ ≤ ρ * exp (t * ((4 + 2 t) / (1 - t²))) * ‖deriv F c‖` on
  `closedBall c ρ`, where `t = ρ / R`.
* `TauCeti.exists_norm_sub_le_mul_norm_deriv_of_injOn`: for `0 < R`, every `ρ < R` there is
  `C(ρ) ≥ 0` such that every injective holomorphic `F` on `ball c R` satisfies
  `‖F z - F c‖ ≤ C(ρ) * ‖deriv F c‖` on `closedBall c ρ`.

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

/-- For `z` in the unit disc, precomposition with the disc automorphism
`w ↦ (w + z) / (1 + conj z * w)` preserves holomorphy and injectivity on the disc. -/
private lemma differentiableOn_and_injOn_comp_moebius {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun w : ℂ => f ((w + z) / (1 + conj z * w))) (Metric.ball 0 1) ∧
      Set.InjOn (fun w : ℂ => f ((w + z) / (1 + conj z * w))) (Metric.ball 0 1) := by
  have hz_norm : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  have hna : ‖-z‖ < 1 := by simpa using hz_norm
  let M : ℂ → ℂ := fun w => (w + z) / (1 + conj z * w)
  have hM_diff : DifferentiableOn ℂ M (Metric.ball 0 1) := by
    simpa [M, map_neg] using differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -z) hna
  have hM_maps : MapsTo M (Metric.ball 0 1) (Metric.ball 0 1) := by
    simpa [M, map_neg] using mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -z) hna
  have hM_inj : Set.InjOn M (Metric.ball 0 1) := by
    simpa [M, map_neg] using
      (leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -z) hna).injOn
  exact ⟨hf.comp hM_diff hM_maps, hinj.comp hM_inj hM_maps⟩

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
  -- The composite `h = F ∘ M` is univalent, with `h' 0 = F'(z) K` and `h'' 0` computed above.
  let h : ℂ → ℂ := fun w => F ((w + z) / (1 + conj z * w))
  obtain ⟨hh_diff, hh_inj⟩ := differentiableOn_and_injOn_comp_moebius hF hinj hz
  have hh_deriv0 : deriv h 0 = deriv F z * K := by
    have hder := deriv_comp_unitDiscMoebiusFormula_zero (f := F) (z := z)
      (hF_an z hz).differentiableAt
    simpa [h, K] using hder
  have hF_deriv_ne : deriv F z ≠ 0 :=
    deriv_ne_zero_of_injOn hF hball hinj hz
  -- Apply the scale-invariant coefficient bound to `h`.
  have hbieb : ‖iteratedDeriv 2 h 0‖ ≤ 4 * ‖deriv h 0‖ := by
    simpa using
      mul_norm_iteratedDeriv_two_le_four_mul_norm_deriv_of_injOn (c := 0) (R := 1) zero_lt_one
        hh_diff hh_inj
  have hh_iter : iteratedDeriv 2 h 0 =
      deriv (deriv F) z * K ^ 2 + deriv F z * (-2 * conj z * K) := by
    have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w :=
      hF_an.differentiableOn.eventually_differentiableAt (hball.mem_nhds hz)
    have hcomp := iteratedDeriv_two_comp_unitDiscMoebiusFormula_zero (f := F) (z := z) hev
      (hF_an z hz).deriv.differentiableAt
    simpa [h, K] using hcomp
  have hmain : ‖deriv (deriv F) z * K ^ 2 + deriv F z * (-2 * conj z * K)‖ ≤
      4 * ‖deriv F z * K‖ := by
    rwa [hh_iter, hh_deriv0] at hbieb
  -- Factor out the nonzero scalar `F'(z) K`.
  have hfactor : deriv (deriv F) z * K ^ 2 + deriv F z * (-2 * conj z * K) =
      deriv F z * K * (K * logDeriv (deriv F) z - 2 * conj z) := by
    rw [logDeriv_apply]
    field_simp [hF_deriv_ne]
    ring
  have hmain' : ‖deriv F z * K‖ * ‖K * logDeriv (deriv F) z - 2 * conj z‖ ≤
      ‖deriv F z * K‖ * 4 := by
    rw [hfactor, norm_mul] at hmain
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
  have hcpos : 0 < ‖deriv F z * K‖ :=
    norm_pos_iff.mpr (mul_ne_zero hF_deriv_ne hK_ne)
  have hfin := le_of_mul_le_mul_left hmain' hcpos
  simpa [K] using hfin

/-- **Pre-Schwarzian estimate from Bieberbach's second coefficient bound.** For univalent
holomorphic `f` on a disc `ball c R` with `0 < R` and `z` in that disc,
`‖(R ^ 2 - (z - c) * conj (z - c)) * logDeriv (deriv f) z - 2 * conj (z - c)‖ ≤ 4 * R`.
The unit-disc case is `c = 0`, `R = 1`. -/
theorem norm_sq_sub_mul_conj_mul_logDeriv_deriv_sub_le_four_mul_of_injOn {f : ℂ → ℂ} {c : ℂ}
    {R : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hinj : Set.InjOn f (Metric.ball c R)) :
    ∀ z ∈ Metric.ball c R,
      ‖(R ^ 2 - (z - c) * conj (z - c)) * logDeriv (deriv f) z - 2 * conj (z - c)‖ ≤ 4 * R := by
  intro z hz
  let F : ℂ → ℂ := fun w => f (c + (R : ℂ) * w)
  obtain ⟨hF_diff, hF_inj⟩ := comp_affine_differentiableOn_and_injOn hR hf hinj
  have hz_norm : ‖z - c‖ < R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  set w : ℂ := (z - c) / (R : ℂ) with hw_def
  have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hw_def, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
    exact (div_lt_one hR).mpr hz_norm
  have hzb : c + (R : ℂ) * w = z := by
    rw [hw_def, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne'), add_sub_cancel]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hf_deriv_ne : deriv f z ≠ 0 := deriv_ne_zero_of_injOn hf isOpen_ball hinj hz
  have hderiv_F : deriv F w = (R : ℂ) * deriv f z := by
    have h := congrFun (deriv_comp_affine c (R : ℂ) f) w
    simpa [F, hzb, smul_eq_mul] using h
  have hderiv2_F : deriv (deriv F) w = (R : ℂ) ^ 2 * deriv (deriv f) z := by
    have h := congrFun (iteratedDeriv_comp_affine (n := 2) c (R : ℂ) f) w
    rw [hzb] at h
    simpa [F, iteratedDeriv_succ, iteratedDeriv_one, smul_eq_mul] using h
  have hconj_w : conj w = conj (z - c) / (R : ℂ) := by
    rw [hw_def, map_div₀, Complex.conj_ofReal]
  have h1w : 1 - w * conj w =
      ((R : ℂ) ^ 2 - (z - c) * conj (z - c)) / (R : ℂ) ^ 2 := by
    rw [hw_def, hconj_w]
    field_simp [hRne]
  have hlog : logDeriv (deriv F) w = (R : ℂ) * logDeriv (deriv f) z := by
    rw [logDeriv_apply, logDeriv_apply, hderiv2_F, hderiv_F]
    field_simp [hRne, hf_deriv_ne]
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
private lemma norm_logDeriv_deriv_le {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hinj : Set.InjOn f (Metric.ball c R)) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    ‖logDeriv (deriv f) w‖ ≤ (4 * R + 2 * ‖w - c‖) / (R ^ 2 - ‖w - c‖ ^ 2) := by
  have hw_norm_lt : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hden_pos : 0 < R ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c), hR]
  have hpre := norm_sq_sub_mul_conj_mul_logDeriv_deriv_sub_le_four_mul_of_injOn hR hf hinj w hw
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
private lemma norm_logDeriv_deriv_le_of_mem_closedBall {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hinj : Set.InjOn f (Metric.ball c R))
    {ρ : ℝ} (hρR : ρ < R) :
    ∀ w ∈ Metric.closedBall c ρ,
      ‖logDeriv (deriv f) w‖ ≤ (4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2) := by
  intro w hw
  have hw_le : ‖w - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hρ0 : 0 ≤ ρ := (norm_nonneg (w - c)).trans hw_le
  have hw_lt : ‖w - c‖ < R := lt_of_le_of_lt hw_le hρR
  have hw_ball : w ∈ Metric.ball c R := by rw [Metric.mem_ball, dist_eq_norm]; exact hw_lt
  have hden_w : 0 < R ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c), hR]
  have hden_ρ : 0 < R ^ 2 - ρ ^ 2 := by nlinarith [hρ0, hR]
  have hbase := norm_logDeriv_deriv_le hR hf hinj hw_ball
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

/-- **Exponential comparison for a logarithmic derivative.** If `L` is a holomorphic logarithm of
`f'` on `ball c R` and `‖L'‖ ≤ M` on `closedBall c ρ`, then
`‖f' z‖ ≤ ‖f' c‖ * exp (ρ * M)` on `closedBall c ρ`. -/
private lemma norm_deriv_le_mul_exp_of_logarithm {f L : ℂ → ℂ} {c : ℂ} {R ρ M : ℝ}
    (hR : 0 < R) (hρR : ρ < R)
    (hL : AnalyticOnNhd ℂ L (Metric.ball c R))
    (hL_exp : EqOn (Complex.exp ∘ L) (deriv f) (Metric.ball c R))
    (hL_deriv : ∀ w ∈ Metric.closedBall c ρ, ‖deriv L w‖ ≤ M) :
    ∀ z ∈ Metric.closedBall c ρ,
      ‖deriv f z‖ ≤ ‖deriv f c‖ * Real.exp (ρ * M) := by
  intro z hz
  have hz_le : ‖z - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hz_ball : z ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hz_le hρR
  have hL_bound : ‖L z - L c‖ ≤ M * ρ :=
    norm_image_sub_le_of_norm_deriv_le_closedBall (g := L) (c := c) (ρ := ρ) (M := M)
      (fun w hw => (hL w (closedBall_subset_ball hρR hw)).differentiableAt) hL_deriv z hz
  have hLz_re : (L z).re ≤ (L c).re + ρ * M := by
    have hsub := Complex.re_le_norm (L z - L c)
    rw [Complex.sub_re] at hsub
    linarith
  -- Compare `‖f' z‖ = exp (re (L z))` with `‖f' c‖ = exp (re (L c))`.
  have hLc_exp : Real.exp (L c).re = ‖deriv f c‖ := by
    have hc : Complex.exp (L c) = deriv f c := by
      simpa [Function.comp_def] using hL_exp (Metric.mem_ball_self hR)
    rw [← hc, Complex.norm_exp]
  have hnorm_deriv : ‖deriv f z‖ = Real.exp (L z).re := by
    have hzexp : Complex.exp (L z) = deriv f z := by
      simpa [Function.comp_def] using hL_exp hz_ball
    rw [← hzexp, Complex.norm_exp]
  rw [hnorm_deriv]
  calc
    Real.exp (L z).re ≤ Real.exp ((L c).re + ρ * M) := Real.exp_le_exp.mpr hLz_re
    _ = Real.exp (L c).re * Real.exp (ρ * M) := Real.exp_add _ _
    _ = ‖deriv f c‖ * Real.exp (ρ * M) := by rw [hLc_exp]

/-- **Derivative growth on a compact subdisc.** If `f` is injective and holomorphic on `ball c R`
with `0 < R` and `ρ < R`, then
`‖f' z‖ ≤ ‖f' c‖ * exp (t * ((4 + 2 t) / (1 - t²)))` for every `z ∈ closedBall c ρ`, where
`t = ρ / R`. The unit-disc case is `c = 0`, `R = 1`. -/
theorem norm_deriv_le_mul_exp_of_injOn {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hinj : Set.InjOn f (Metric.ball c R))
    {ρ : ℝ} (hρR : ρ < R) :
    ∀ z ∈ Metric.closedBall c ρ,
      ‖deriv f z‖ ≤ ‖deriv f c‖ *
        Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))) := by
  have hcball : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball c R) := hf.analyticOnNhd isOpen_ball
  have hderiv_ne : ∀ w ∈ Metric.ball c R, deriv f w ≠ 0 := fun w hw =>
    deriv_ne_zero_of_injOn hf isOpen_ball hinj hw
  -- A holomorphic logarithm `L` of `f'` on `ball c R`, with `L c = log (f' c)`.
  obtain ⟨L, hL_an, -, hL_exp⟩ :=
    hf_an.deriv.exists_eqOn_exp_comp_ball hderiv_ne (Complex.exp_log (hderiv_ne c hcball))
  have hpoint := norm_logDeriv_deriv_le_of_mem_closedBall hR hf hinj hρR
  have hL_deriv_bound : ∀ w ∈ Metric.closedBall c ρ,
      ‖deriv L w‖ ≤ (4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2) := by
    intro w hw
    have hw_le : ‖w - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hw_ball : w ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hw_le hρR
    rw [deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hL_an.differentiableOn hL_exp hw_ball]
    rw [logDeriv_apply]
    exact hpoint w hw
  have hbound := norm_deriv_le_mul_exp_of_logarithm hR hρR hL_an hL_exp hL_deriv_bound
  intro z hz
  have hz_le : ‖z - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hρ0 : 0 ≤ ρ := (norm_nonneg (z - c)).trans hz_le
  have hden : R ^ 2 - ρ ^ 2 ≠ 0 := by
    have hpos : 0 < R ^ 2 - ρ ^ 2 := by nlinarith [hρ0, hR, hρR]
    exact hpos.ne'
  have hM : ρ * ((4 * R + 2 * ρ) / (R ^ 2 - ρ ^ 2)) =
      (ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2)) := by
    field_simp [hR.ne', hden]
  simpa [hM] using hbound z hz

/-- **Coarse growth bound for univalent functions on a disc, with explicit constant.** For `0 < R`
and `ρ < R`, every injective holomorphic `F : ball c R → ℂ` satisfies
`‖F z - F c‖ ≤ ρ * exp (t * ((4 + 2 t) / (1 - t²))) * ‖deriv F c‖` for all
`z ∈ closedBall c ρ`, where `t = ρ / R`. This is a growth estimate and is translation-invariant:
no normalization `F c = 0` is required. The unit-disc case is `c = 0`, `R = 1`. -/
theorem norm_sub_le_mul_norm_deriv_of_injOn {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hinj : Set.InjOn f (Metric.ball c R))
    {ρ : ℝ} (hρR : ρ < R) {z : ℂ} (hz : z ∈ Metric.closedBall c ρ) :
    ‖f z - f c‖ ≤
      ρ * Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))) * ‖deriv f c‖ := by
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball c R) := hf.analyticOnNhd isOpen_ball
  have hbound := norm_deriv_le_mul_exp_of_injOn hR hf hinj hρR
  have hconv := norm_image_sub_le_of_norm_deriv_le_closedBall (g := f) (c := c) (ρ := ρ)
    (M := ‖deriv f c‖ * Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))))
    (fun w hw => (hf_an w (closedBall_subset_ball hρR hw)).differentiableAt) hbound z hz
  calc
    ‖f z - f c‖ ≤
        (‖deriv f c‖ * Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2)))) * ρ :=
      hconv
    _ = ρ * Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))) * ‖deriv f c‖ := by
      ring

/-- **Coarse growth bound for univalent functions on a disc.** For `0 < R` and every `ρ < R`
there is `C(ρ) ≥ 0` such that every injective holomorphic `F` on `ball c R` satisfies
`‖F z - F c‖ ≤ C(ρ) ‖deriv F c‖` for all `z ∈ closedBall c ρ`. This is a growth estimate and is
translation-invariant: no normalization `F c = 0` is required. The unit-disc case is `c = 0`,
`R = 1`. -/
theorem exists_norm_sub_le_mul_norm_deriv_of_injOn {c : ℂ} {R : ℝ} (hR : 0 < R) :
    ∀ ρ : ℝ, ρ < R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball c R) →
        Set.InjOn f (Metric.ball c R) →
        ∀ z ∈ Metric.closedBall c ρ, ‖f z - f c‖ ≤ C * ‖deriv f c‖ := by
  intro ρ hρR
  by_cases hρ0 : 0 ≤ ρ
  · refine ⟨ρ * Real.exp ((ρ / R) * ((4 + 2 * (ρ / R)) / (1 - (ρ / R) ^ 2))),
      mul_nonneg hρ0 (Real.exp_pos _).le, fun f hf hinj z hz => ?_⟩
    exact norm_sub_le_mul_norm_deriv_of_injOn hR hf hinj hρR hz
  · refine ⟨0, le_rfl, fun f _ _ z hz => ?_⟩
    exfalso
    have hz' : ‖z - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    linarith [norm_nonneg (z - c)]

end TauCeti

end

end
