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
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Calculus.IteratedDeriv.CompSq
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# A coarse growth bound for univalent functions

This file proves a coarse bound on `‖f'‖` on compact subdiscs of the unit disc for univalent
holomorphic functions. For `0 ≤ ρ < 1`, every injective holomorphic `f : 𝔻 → ℂ` satisfies
`‖f' z‖ ≤ ‖f' 0‖ * exp (ρ * ((4 + 2ρ) / (1 - ρ²)))` on `closedBall 0 ρ`
(`TauCeti.norm_deriv_le_mul_exp_of_injOn`). Integrating this derivative bound along segments gives
the compact-subset growth estimates `TauCeti.norm_sub_le_mul_norm_deriv_of_injOn` and
`TauCeti.exists_norm_sub_le_mul_norm_deriv_of_injOn`. These are coarse estimates compared with the
classical distortion theorem and are translation-invariant: no normalization `F 0 = 0` is required.
The derivative and growth bounds give compact-subdisc estimates for a family of univalent maps,
the local-boundedness input to normality arguments (Montel's theorem), while the growth bound
controls `‖F z - F 0‖` in terms of the normalization `‖F' 0‖` at `0`.

The proof uses Bieberbach's second coefficient bound in its scale-invariant form
(`TauCeti.norm_iteratedDeriv_two_le_four_mul_norm_deriv`) to obtain the pre-Schwarzian estimate
`‖(1 - z * conj z) * logDeriv (deriv f) z - 2 * conj z‖ ≤ 4` for any univalent `f` on the disc.
This is done by precomposing `f` with the disc automorphism sending `0` to `z` and applying the
coefficient bound to the resulting map. A holomorphic logarithm of `f'` on the disc, together with
the mean value inequality on the convex closed disc `closedBall 0 ρ`, then bounds `‖f' z‖` by
`‖f' 0‖ * exp (ρ * ((4 + 2ρ) / (1 - ρ²)))` on `closedBall 0 ρ`. The same mean value inequality
bounds `‖F z - F 0‖`, so no normalization of `F` is needed.

## Main declarations

* `TauCeti.norm_one_sub_mul_conj_mul_logDeriv_deriv_sub_le_four_of_injOn`: for univalent
  holomorphic `f` on the unit disc and `z` in the disc,
  `‖(1 - z * conj z) * logDeriv (deriv f) z - 2 * conj z‖ ≤ 4`.
* `TauCeti.norm_deriv_le_mul_exp_of_injOn`: for univalent holomorphic `f` on the unit disc and
  `0 ≤ ρ < 1`, `‖f' z‖ ≤ ‖f' 0‖ * exp (ρ * ((4 + 2ρ) / (1 - ρ²)))` on `closedBall 0 ρ`.
* `TauCeti.norm_sub_le_mul_norm_deriv_of_injOn`: for univalent holomorphic `F` on the unit disc
  and `0 ≤ ρ < 1`, `‖F z - F 0‖ ≤ ρ * exp (ρ * ((4 + 2ρ) / (1 - ρ²))) * ‖deriv F 0‖` on
  `closedBall 0 ρ`.
* `TauCeti.exists_norm_sub_le_mul_norm_deriv_of_injOn`: for every `0 ≤ ρ < 1` there is `C(ρ) ≥ 0`
  such that every injective holomorphic `F` on the unit disc satisfies
  `‖F z - F 0‖ ≤ C(ρ) * ‖deriv F 0‖` on `closedBall 0 ρ`.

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

/-- First derivative at `0` of `w ↦ f ((w + z) / (1 + conj z * w))`, for `f` holomorphic at `z`. -/
private lemma deriv_comp_moebius_at_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun w : ℂ => f ((w + z) / (1 + conj z * w))) 0 =
      deriv f z * (1 - z * conj z) := by
  have hM_deriv : HasDerivAt (fun w : ℂ => (w + z) / (1 + conj z * w))
      (1 - z * conj z) 0 := by
    have h := hasDerivAt_mul_add_div_mul_add (k := (1 : ℂ)) (l := z) (m := conj z) (n := 1)
      (z := 0) (by norm_num)
    have hfun : (fun w : ℂ => (1 * w + z) / (conj z * w + 1)) =
        fun w : ℂ => (w + z) / (1 + conj z * w) := by
      funext w
      simp [mul_comm, add_comm]
    rw [hfun] at h
    simpa using h
  have hf_at : HasDerivAt f (deriv f z) ((0 + z) / (1 + conj z * 0)) := by
    have h0 : (0 + z) / (1 + conj z * 0) = z := by simp
    rw [h0]
    exact (hf z hz).differentiableAt.hasDerivAt
  have h := hf_at.comp 0 hM_deriv
  simpa [Function.comp_def] using h.deriv

/-- Second derivative at `0` of `w ↦ f ((w + z) / (1 + conj z * w))`, for `f` holomorphic on the
unit disc and `z` in the disc. -/
private lemma iteratedDeriv_two_comp_moebius_at_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv 2 (fun w : ℂ => f ((w + z) / (1 + conj z * w))) 0 =
      deriv (deriv f) z * (1 - z * conj z) ^ 2 +
        deriv f z * (-2 * conj z * (1 - z * conj z)) := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0 : (1 * (0 : ℂ) + z) / (conj z * 0 + 1) = z := by simp
  have hev : ∀ᶠ w in 𝓝 ((1 * (0 : ℂ) + z) / (conj z * 0 + 1)), DifferentiableAt ℂ f w := by
    rw [h0]
    exact hf.differentiableOn.eventually_differentiableAt (hball.mem_nhds hz)
  have hf_deriv_at : DifferentiableAt ℂ (deriv f) ((1 * (0 : ℂ) + z) / (conj z * 0 + 1)) := by
    rw [h0]
    exact (hf z hz).deriv.differentiableAt
  have hder := hasDerivAt_deriv_comp_mul_add_div_mul_add (f := f) (k := (1 : ℂ)) (l := z)
    (m := conj z) (n := 1) (z := 0) (by norm_num) hev hf_deriv_at
  have hfun : (fun w : ℂ => f ((1 * w + z) / (conj z * w + 1))) =
      fun w : ℂ => f ((w + z) / (1 + conj z * w)) := by
    funext w
    simp only [one_mul, add_comm (conj z * w)]
  rw [hfun] at hder
  rw [iteratedDeriv_two, hder.deriv]
  simp

/-- **Pre-Schwarzian estimate from Bieberbach's second coefficient bound.** For univalent
holomorphic `f` on the unit disc and `z` in the disc,
`‖(1 - z * conj z) * logDeriv (deriv f) z - 2 * conj z‖ ≤ 4`. -/
theorem norm_one_sub_mul_conj_mul_logDeriv_deriv_sub_le_four_of_injOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖(1 - z * conj z) * logDeriv (deriv f) z - 2 * conj z‖ ≤ 4 := by
  intro z hz
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 1) := hf.analyticOnNhd hball
  have hz_norm : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  let K : ℂ := 1 - z * conj z
  have hK_ne : K ≠ 0 := by
    have h := one_sub_conj_mul_ne_zero_of_mem_ball hz hz
    simpa [K, mul_comm] using h
  -- The disc automorphism `M` sending `0` to `z`.
  let M : ℂ → ℂ := fun w => (w + z) / (1 + conj z * w)
  have hna : ‖-z‖ < 1 := by simpa using hz_norm
  have hM_diff : DifferentiableOn ℂ M (Metric.ball 0 1) := by
    simpa [M, map_neg] using differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -z) hna
  have hM_maps : MapsTo M (Metric.ball 0 1) (Metric.ball 0 1) := by
    simpa [M, map_neg] using mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -z) hna
  have hM_inj : Set.InjOn M (Metric.ball 0 1) := by
    simpa [M, map_neg] using
      (leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -z) hna).injOn
  -- The composite `h = f ∘ M` is univalent, with `h' 0 = f'(z) K` and `h'' 0` computed above.
  let h : ℂ → ℂ := fun w => f (M w)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    hf.comp hM_diff hM_maps
  have hh_inj : Set.InjOn h (Metric.ball 0 1) := hinj.comp hM_inj hM_maps
  have hh_deriv0 : deriv h 0 = deriv f z * K := by
    simpa [h, M, K] using deriv_comp_moebius_at_zero hf_an hz
  have hf_deriv_ne : deriv f z ≠ 0 :=
    deriv_ne_zero_of_injOn hf hball hinj hz
  have hh_deriv_ne : deriv h 0 ≠ 0 := by
    rw [hh_deriv0]
    exact mul_ne_zero hf_deriv_ne hK_ne
  -- Apply the scale-invariant coefficient bound to `h`.
  have hbieb : ‖iteratedDeriv 2 h 0‖ ≤ 4 * ‖deriv h 0‖ := by
    simpa using
      norm_iteratedDeriv_two_le_four_mul_norm_deriv (c := 0) (R := 1) zero_lt_one hh_diff hh_inj
  have hh_iter : iteratedDeriv 2 h 0 =
      deriv (deriv f) z * K ^ 2 + deriv f z * (-2 * conj z * K) := by
    simpa [h, M, K] using iteratedDeriv_two_comp_moebius_at_zero hf_an hz
  have hmain : ‖deriv (deriv f) z * K ^ 2 + deriv f z * (-2 * conj z * K)‖ ≤
      4 * ‖deriv f z * K‖ := by
    rwa [hh_iter, hh_deriv0] at hbieb
  -- Factor out the nonzero scalar `f'(z) K`.
  have hfactor : deriv (deriv f) z * K ^ 2 + deriv f z * (-2 * conj z * K) =
      deriv f z * K * (K * logDeriv (deriv f) z - 2 * conj z) := by
    rw [logDeriv_apply]
    field_simp [hf_deriv_ne]
    ring
  have hmain' : ‖deriv f z * K‖ * ‖K * logDeriv (deriv f) z - 2 * conj z‖ ≤
      ‖deriv f z * K‖ * 4 := by
    rw [hfactor, norm_mul] at hmain
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
  have hcpos : 0 < ‖deriv f z * K‖ :=
    norm_pos_iff.mpr (by rw [← hh_deriv0]; exact hh_deriv_ne)
  have hfin := le_of_mul_le_mul_left hmain' hcpos
  simpa [K] using hfin

/-- Pointwise pre-Schwarzian bound in terms of the norm of the point. -/
private lemma norm_logDeriv_deriv_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖logDeriv (deriv f) w‖ ≤ (4 + 2 * ‖w‖) / (1 - ‖w‖ ^ 2) := by
  have hw_norm_lt : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
  have hden_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hpre := norm_one_sub_mul_conj_mul_logDeriv_deriv_sub_le_four_of_injOn hf hinj w hw
  have hKnorm : ‖1 - w * conj w‖ = 1 - ‖w‖ ^ 2 := by
    have h := norm_one_sub_conj_mul_self_of_norm_le_one (w := w) hw_norm_lt.le
    simpa [mul_comm] using h
  have hKa : ‖(1 - w * conj w) * logDeriv (deriv f) w‖ ≤ 4 + 2 * ‖w‖ := by
    calc
      ‖(1 - w * conj w) * logDeriv (deriv f) w‖
          = ‖((1 - w * conj w) * logDeriv (deriv f) w - 2 * conj w) +
              2 * conj w‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖(1 - w * conj w) * logDeriv (deriv f) w - 2 * conj w‖ +
            ‖2 * conj w‖ := norm_add_le _ _
      _ ≤ 4 + 2 * ‖w‖ := by
          have h2 : ‖2 * conj w‖ = 2 * ‖w‖ := by
            rw [norm_mul, Complex.norm_conj]
            norm_num
          rw [h2]
          linarith
  have hnormA : (1 - ‖w‖ ^ 2) * ‖logDeriv (deriv f) w‖ ≤ 4 + 2 * ‖w‖ := by
    simpa [norm_mul, hKnorm] using hKa
  rw [le_div_iff₀ hden_pos]
  linarith

/-- On a compact subdisc of radius `ρ < 1`, the pre-Schwarzian derivative `logDeriv (deriv f)` of
a univalent function is bounded by `(4 + 2 ρ) / (1 - ρ²)`. This is the monotonicity of
`t ↦ (4 + 2 t) / (1 - t²)` together with the pointwise pre-Schwarzian bound. -/
private lemma norm_logDeriv_deriv_le_of_mem_closedBall {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖logDeriv (deriv f) w‖ ≤ (4 + 2 * ρ) / (1 - ρ ^ 2) := by
  intro w hw
  have hw_le : ‖w‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hw
  have hw_lt : ‖w‖ < 1 := lt_of_le_of_lt hw_le hρ1
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; exact hw_lt
  have hden_w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hden_ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hbase := norm_logDeriv_deriv_le hf hinj hw_ball
  refine hbase.trans ?_
  rw [div_le_div_iff₀ hden_w hden_ρ]
  have hdiff : (4 + 2 * ρ) * (1 - ‖w‖ ^ 2) - (4 + 2 * ‖w‖) * (1 - ρ ^ 2) =
      (ρ - ‖w‖) * (2 + 4 * (ρ + ‖w‖) + 2 * ρ * ‖w‖) := by ring
  have hfac : 0 ≤ 2 + 4 * (ρ + ‖w‖) + 2 * ρ * ‖w‖ := by
    nlinarith [norm_nonneg w, hρ0]
  have hprod : 0 ≤ (4 + 2 * ρ) * (1 - ‖w‖ ^ 2) - (4 + 2 * ‖w‖) * (1 - ρ ^ 2) := by
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hw_le) hfac
  linarith

/-- **Mean value bound on a closed subdisc.** If `g` is holomorphic on the unit disc and
`‖g'‖ ≤ M` on `closedBall 0 ρ`, then `‖g z - g 0‖ ≤ M * ρ` there. -/
private lemma norm_sub_le_of_norm_deriv_le {g : ℂ → ℂ} {ρ M : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hderiv : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, ‖deriv g w‖ ≤ M) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖g z - g 0‖ ≤ M * ρ := by
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (deriv g 0)).trans (hderiv 0 (mem_closedBall_self hρ0))
  intro z hz
  have hz_le : ‖z‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hz
  have h := (_root_.convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
    (C := M) (f := g)
    (fun w hw => (hg w (closedBall_subset_ball hρ1 hw)).differentiableAt)
    hderiv (mem_closedBall_self hρ0) hz
  calc
    ‖g z - g 0‖ ≤ M * ‖z - 0‖ := h
    _ = M * ‖z‖ := by rw [sub_zero]
    _ ≤ M * ρ := mul_le_mul_of_nonneg_left hz_le hM_nonneg

/-- **Exponential comparison for a logarithmic derivative.** If `L` is a holomorphic logarithm of
`f'` on the unit disc and `‖L'‖ ≤ M` on `closedBall 0 ρ`, then
`‖f' z‖ ≤ ‖f' 0‖ * exp (ρ * M)` on `closedBall 0 ρ`. -/
private lemma norm_deriv_le_mul_exp_of_logarithm {f L : ℂ → ℂ} {ρ M : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hL : AnalyticOnNhd ℂ L (Metric.ball 0 1))
    (hL_exp : EqOn (Complex.exp ∘ L) (deriv f) (Metric.ball 0 1))
    (hL_deriv : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, ‖deriv L w‖ ≤ M) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖deriv f z‖ ≤ ‖deriv f 0‖ * Real.exp (ρ * M) := by
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  intro z hz
  have hz_le : ‖z‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz_le hρ1
  have hL_bound : ‖L z - L 0‖ ≤ M * ρ :=
    norm_sub_le_of_norm_deriv_le hρ0 hρ1 hL hL_deriv z hz
  have hLz_re : (L z).re ≤ (L 0).re + ρ * M := by
    have hsub := Complex.re_le_norm (L z - L 0)
    rw [Complex.sub_re] at hsub
    linarith
  -- Compare `‖f' z‖ = exp (re (L z))` with `‖f' 0‖ = exp (re (L 0))`.
  have hL0_exp : Real.exp (L 0).re = ‖deriv f 0‖ := by
    have h0 : Complex.exp (L 0) = deriv f 0 := by
      simpa [Function.comp_def] using hL_exp h0ball
    rw [← h0, Complex.norm_exp]
  have hnorm_deriv : ‖deriv f z‖ = Real.exp (L z).re := by
    have hzexp : Complex.exp (L z) = deriv f z := by
      simpa [Function.comp_def] using hL_exp hz_ball
    rw [← hzexp, Complex.norm_exp]
  rw [hnorm_deriv]
  calc
    Real.exp (L z).re ≤ Real.exp ((L 0).re + ρ * M) := Real.exp_le_exp.mpr hLz_re
    _ = Real.exp (L 0).re * Real.exp (ρ * M) := Real.exp_add _ _
    _ = ‖deriv f 0‖ * Real.exp (ρ * M) := by rw [hL0_exp]

/-- **Derivative growth on a compact subdisc.** If `f` is injective and holomorphic on the unit
disc and `0 ≤ ρ < 1`, then `‖f' z‖` is bounded on `closedBall 0 ρ` by `‖f' 0‖` times
`exp (ρ * ((4 + 2ρ) / (1 - ρ²)))`: the exponential of `ρ` times the supremum bound
`(4 + 2ρ) / (1 - ρ²)` on the pre-Schwarzian quotient, obtained from the mean value inequality. -/
theorem norm_deriv_le_mul_exp_of_injOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖deriv f z‖ ≤ ‖deriv f 0‖ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2))) := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 1) := hf.analyticOnNhd hball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hderiv_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0 := fun w hw =>
    deriv_ne_zero_of_injOn hf hball hinj hw
  -- A holomorphic logarithm `L` of `f'` on the disc, with `L 0 = log (f' 0)`.
  obtain ⟨L, hL_an, -, hL_exp⟩ :=
    hf_an.deriv.exists_eqOn_exp_comp_ball hderiv_ne (Complex.exp_log (hderiv_ne 0 h0ball))
  have hpoint := norm_logDeriv_deriv_le_of_mem_closedBall hf hinj hρ0 hρ1
  have hL_deriv_bound : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖deriv L w‖ ≤ (4 + 2 * ρ) / (1 - ρ ^ 2) := by
    intro w hw
    have hw_le : ‖w‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hw_le hρ1
    rw [deriv_eq_logDeriv_of_eqOn_exp_comp hball hL_an.differentiableOn hL_exp hw_ball]
    rw [logDeriv_apply]
    exact hpoint w hw
  exact norm_deriv_le_mul_exp_of_logarithm hρ0 hρ1 hL_an hL_exp hL_deriv_bound

/-- **Coarse growth bound for univalent functions on the unit disc, with explicit constant.** For
`0 ≤ ρ < 1`, every injective holomorphic `F : 𝔻 → ℂ` satisfies
`‖F z - F 0‖ ≤ ρ * exp (ρ * ((4 + 2ρ) / (1 - ρ²))) * ‖deriv F 0‖` for all `z ∈ closedBall 0 ρ`.
This is a growth estimate and is translation-invariant: no normalization `F 0 = 0` is required. -/
theorem norm_sub_le_mul_norm_deriv_of_injOn {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hinj : Set.InjOn F (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) ρ) :
    ‖F z - F 0‖ ≤ ρ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2))) * ‖deriv F 0‖ := by
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hbound := norm_deriv_le_mul_exp_of_injOn hF hinj hρ0 hρ1
  have hconv := norm_sub_le_of_norm_deriv_le hρ0 hρ1 hF_an hbound z hz
  calc
    ‖F z - F 0‖ ≤ (‖deriv F 0‖ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)))) * ρ := hconv
    _ = ρ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2))) * ‖deriv F 0‖ := by ring

/-- **Coarse growth bound for univalent functions on the unit disc.** For every `0 ≤ ρ < 1` there
is `C(ρ) ≥ 0` such that every injective holomorphic `F : 𝔻 → ℂ` satisfies
`‖F z - F 0‖ ≤ C(ρ) ‖deriv F 0‖` for all `z ∈ closedBall 0 ρ`. This is a growth estimate and is
translation-invariant: no normalization `F 0 = 0` is required. -/
theorem exists_norm_sub_le_mul_norm_deriv_of_injOn :
    ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) →
        Set.InjOn F (Metric.ball 0 1) →
        ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖F z - F 0‖ ≤ C * ‖deriv F 0‖ := by
  intro ρ hρ0 hρ1
  let C : ℝ := ρ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)))
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg hρ0 (Real.exp_pos _).le
  refine ⟨C, hC, fun F hF hinj z hz => ?_⟩
  exact norm_sub_le_mul_norm_deriv_of_injOn hρ0 hρ1 hF hinj hz

end TauCeti

end

end
