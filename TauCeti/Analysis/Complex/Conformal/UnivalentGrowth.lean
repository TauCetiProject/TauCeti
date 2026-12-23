/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import TauCeti.Analysis.Complex.Conformal.Bieberbach
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# A coarse growth bound for univalent functions

This file proves `TauCeti.univalentGrowthBound`, the compact-subset growth estimate for univalent
functions on the unit disc needed to obtain normality of the derivative-normalized Green factors in
the parabolic case of the uniformization theorem. It is a growth bound, not a bound on the
derivative itself; the classical distortion theorem concerns `‖F'‖`.

The proof uses Bieberbach's second coefficient bound in its scale-invariant form
(`TauCeti.norm_iteratedDeriv_two_le_four_mul_norm_deriv`) to obtain the pre-Schwarzian estimate
`‖(1 - z * conj z) * f''(z) / f'(z) - 2 * conj z‖ ≤ 4` for any univalent `f` on the disc. This is
done by precomposing `f` with the disc automorphism sending `0` to `z` and applying the coefficient
bound to the resulting map. A holomorphic logarithm of `f'` on the disc then bounds `‖f'‖` on
compact subsets via the exponential of an integral of the pre-Schwarzian estimate. Finally the
mean value inequality on the convex closed disc `closedBall 0 ρ` bounds `‖F z - F 0‖`, so no
normalization of `F` is needed.

## Main declarations

* `TauCeti.preSchwarzian_bound`: for univalent holomorphic `f` on the unit disc and `z` in the disc,
  `‖(1 - z * conj z) * f''(z) / f'(z) - 2 * conj z‖ ≤ 4`.
* `TauCeti.univalentGrowthBound`: for every `ρ < 1` there is `C(ρ) > 0` such that every injective
  holomorphic `F` on the unit disc satisfies `‖F z - F 0‖ ≤ C(ρ) * ‖deriv F 0‖` on
  `closedBall 0 ρ`.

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

/-- In one complex variable, the second iterated derivative is the derivative of the derivative. -/
private lemma iteratedDeriv_two_eq (f : ℂ → ℂ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]

/-- **Pre-Schwarzian estimate from Bieberbach's second coefficient bound.** For univalent
holomorphic `f` on the unit disc and `z` in the disc,
`‖(1 - z * conj z) * f''(z) / f'(z) - 2 * conj z‖ ≤ 4`. -/
private lemma preSchwarzian_bound {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖(1 - z * conj z) * (deriv (deriv f) z / deriv f z) - 2 * conj z‖ ≤ 4 := by
  intro z hz
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hz_norm : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  let K : ℂ := 1 - z * conj z
  have hK_ne : K ≠ 0 := by
    have h := one_sub_conj_mul_ne_zero_of_mem_ball hz hz
    simpa [K, mul_comm] using h
  -- The disc automorphism sending `0` to `z`, and its properties.
  let T : ℂ → ℂ := fun w => (w - (-z)) / (1 - conj (-z) * w)
  have hna : ‖-z‖ < 1 := by simpa using hz_norm
  have hT_diff : DifferentiableOn ℂ T (Metric.ball 0 1) :=
    differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hna
  have hT_maps : MapsTo T (Metric.ball 0 1) (Metric.ball 0 1) :=
    mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hna
  have hT_inj : Set.InjOn T (Metric.ball 0 1) :=
    (leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hna).injOn
  have hT0 : T 0 = z := by simp [T]
  have hT_deriv0 : HasDerivAt T K 0 := by
    have h := hasDerivAt_unitDiscMoebiusFormula (-z) 0 (by simp)
    have hK : (1 - conj (-z) * (-z)) / (1 - conj (-z) * 0) ^ 2 = K := by
      simp [map_neg]
      ring
    rwa [hK] at h
  -- The composite `h = f ∘ T` is univalent, and `h' 0 = f'(z) K`.
  let h : ℂ → ℂ := fun w => f (T w)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    hf.differentiableOn.comp hT_diff hT_maps
  have hh_inj : Set.InjOn h (Metric.ball 0 1) := hinj.comp hT_inj hT_maps
  have hh_deriv0 : deriv h 0 = deriv f z * K := by
    have hcomp := HasDerivAt.comp (h := T) 0
      ((hf (T 0) (hT_maps h0ball)).differentiableAt.hasDerivAt) hT_deriv0
    have hcomp' : HasDerivAt h (deriv f z * K) 0 := by
      simpa [h, hT0, Function.comp_def] using hcomp
    exact hcomp'.deriv
  have hf_deriv_ne : deriv f z ≠ 0 :=
    deriv_ne_zero_of_injOn hf.differentiableOn hball hinj hz
  have hh_deriv_ne : deriv h 0 ≠ 0 := by
    rw [hh_deriv0]
    exact mul_ne_zero hf_deriv_ne hK_ne
  -- Apply the scale-invariant coefficient bound to `h`.
  have hbieb : ‖iteratedDeriv 2 h 0‖ ≤ 4 * ‖deriv h 0‖ :=
    norm_iteratedDeriv_two_le_four_mul_norm_deriv hh_diff hh_inj
  -- The second derivative of `h` at `0` by the chain rule.
  have hh_iter : iteratedDeriv 2 h 0 =
      deriv (deriv f) z * K ^ 2 + deriv f z * (-2 * conj z * K) := by
    have hT_eq : T = fun w : ℂ => (1 * w + z) / (conj z * w + 1) := by
      funext w
      simp [T, map_neg]
      ring
    have hev : ∀ᶠ w in 𝓝 ((1 * (0 : ℂ) + z) / (conj z * 0 + 1)), DifferentiableAt ℂ f w := by
      have hz' : (1 * (0 : ℂ) + z) / (conj z * 0 + 1) = z := by simp
      rw [hz']
      exact hf.differentiableOn.eventually_differentiableAt (hball.mem_nhds hz)
    have hf_deriv_at : DifferentiableAt ℂ (deriv f) ((1 * (0 : ℂ) + z) / (conj z * 0 + 1)) := by
      simpa using (hf z hz).deriv.differentiableAt
    have hder := hasDerivAt_deriv_comp_mul_add_div_mul_add (f := f) (k := (1 : ℂ)) (l := z)
      (m := conj z) (n := 1) (z := 0) (by norm_num) hev hf_deriv_at
    have hfun : (fun w : ℂ => f ((1 * w + z) / (conj z * w + 1))) = h := by
      funext w
      simp [h, hT_eq]
    rw [hfun] at hder
    rw [iteratedDeriv_two_eq, hder.deriv]
    simp
    ring
  have hmain : ‖deriv (deriv f) z * K ^ 2 + deriv f z * (-2 * conj z * K)‖ ≤
      4 * ‖deriv f z * K‖ := by
    rwa [hh_iter, hh_deriv0] at hbieb
  -- Factor out the nonzero scalar `f'(z) K`.
  have hfactor : deriv (deriv f) z * K ^ 2 + deriv f z * (-2 * conj z * K) =
      deriv f z * K * (K * (deriv (deriv f) z / deriv f z) - 2 * conj z) := by
    field_simp [hf_deriv_ne]
    ring
  have hmain' : ‖deriv f z * K‖ * ‖K * (deriv (deriv f) z / deriv f z) - 2 * conj z‖ ≤
      ‖deriv f z * K‖ * 4 := by
    rw [hfactor, norm_mul] at hmain
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
  have hcpos : 0 < ‖deriv f z * K‖ :=
    norm_pos_iff.mpr (by rw [← hh_deriv0]; exact hh_deriv_ne)
  have hfin := le_of_mul_le_mul_left hmain' hcpos
  simpa [K] using hfin

/-- Pointwise pre-Schwarzian bound in terms of the norm of the point. -/
private lemma norm_logDeriv_le {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (deriv f) w / deriv f w‖ ≤ (4 + 2 * ‖w‖) / (1 - ‖w‖ ^ 2) := by
  have hw_norm_lt : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
  have hden_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hpre := preSchwarzian_bound hf hinj w hw
  have hKnorm : ‖1 - w * conj w‖ = 1 - ‖w‖ ^ 2 := by
    have h := norm_one_sub_conj_mul_self_of_norm_le_one (w := w) hw_norm_lt.le
    simpa [mul_comm] using h
  have hKa : ‖(1 - w * conj w) * (deriv (deriv f) w / deriv f w)‖ ≤ 4 + 2 * ‖w‖ := by
    calc
      ‖(1 - w * conj w) * (deriv (deriv f) w / deriv f w)‖
          = ‖((1 - w * conj w) * (deriv (deriv f) w / deriv f w) - 2 * conj w) +
              2 * conj w‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖(1 - w * conj w) * (deriv (deriv f) w / deriv f w) - 2 * conj w‖ +
            ‖2 * conj w‖ := norm_add_le _ _
      _ ≤ 4 + 2 * ‖w‖ := by
          have h2 : ‖2 * conj w‖ = 2 * ‖w‖ := by
            rw [norm_mul, Complex.norm_conj]
            norm_num
          rw [h2]
          linarith
  have hnormA : (1 - ‖w‖ ^ 2) * ‖deriv (deriv f) w / deriv f w‖ ≤ 4 + 2 * ‖w‖ := by
    simpa [norm_mul, hKnorm] using hKa
  rw [le_div_iff₀ hden_pos]
  linarith

/-- On a compact subdisc of radius `ρ < 1`, the quotient `f'' / f'` of a univalent function is
bounded by `(4 + 2 ρ) / (1 - ρ²)`. This is the monotonicity of `t ↦ (4 + 2 t) / (1 - t²)` together
with the pointwise pre-Schwarzian bound. -/
private lemma preSchwarzian_div_bound {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖deriv (deriv f) w / deriv f w‖ ≤ (4 + 2 * ρ) / (1 - ρ ^ 2) := by
  intro w hw
  have hw_le : ‖w‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hw
  have hw_lt : ‖w‖ < 1 := lt_of_le_of_lt hw_le hρ1
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; exact hw_lt
  have hden_w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hden_ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hbase := norm_logDeriv_le hf hinj hw_ball
  refine hbase.trans ?_
  rw [div_le_div_iff₀ hden_w hden_ρ]
  have hdiff : (4 + 2 * ρ) * (1 - ‖w‖ ^ 2) - (4 + 2 * ‖w‖) * (1 - ρ ^ 2) =
      (ρ - ‖w‖) * (2 + 4 * (ρ + ‖w‖) + 2 * ρ * ‖w‖) := by ring
  have hfac : 0 ≤ 2 + 4 * (ρ + ‖w‖) + 2 * ρ * ‖w‖ := by
    nlinarith [norm_nonneg w, hρ0.le]
  have hprod : 0 ≤ (4 + 2 * ρ) * (1 - ‖w‖ ^ 2) - (4 + 2 * ‖w‖) * (1 - ρ ^ 2) := by
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hw_le) hfac
  linarith

/-- **Derivative growth on a compact subdisc.** If `f` is injective and holomorphic on the unit
disc, then `‖f'‖` is bounded on `closedBall 0 ρ` by `‖f' 0‖` times the exponential of the radial
integral of the pre-Schwarzian bound. -/
private lemma norm_deriv_le_of_mem_closedBall {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖deriv f z‖ ≤ ‖deriv f 0‖ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2))) := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hKρ_nonneg : 0 ≤ (4 + 2 * ρ) / (1 - ρ ^ 2) := by
    apply div_nonneg (by linarith)
    nlinarith
  have hpoint := preSchwarzian_div_bound hf hinj hρ0 hρ1
  -- A holomorphic logarithm `L` of `f'` on the simply connected disc.
  have hSC : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    _root_.Convex.isSimplyConnected (_root_.convex_ball (0 : ℂ) 1) (nonempty_ball.2 zero_lt_one)
  have hderiv_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0 := fun w hw =>
    deriv_ne_zero_of_injOn hf.differentiableOn hball hinj hw
  have h0not : (0 : ℂ) ∉ (deriv f) '' Metric.ball 0 1 := by
    rintro ⟨w, hw, hw0⟩
    exact hderiv_ne w hw hw0
  obtain ⟨L, hL_diff, hL_exp⟩ :=
    exists_differentiableOn_eqOn_exp_comp hSC hball hf.deriv.differentiableOn h0not
  have hL_an : AnalyticOnNhd ℂ L (Metric.ball 0 1) := hL_diff.analyticOnNhd hball
  have hL_deriv_bound : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖deriv L w‖ ≤ (4 + 2 * ρ) / (1 - ρ ^ 2) := by
    intro w hw
    have hw_le : ‖w‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hw_le hρ1
    rw [deriv_eq_logDeriv_of_eqOn_exp_comp hball hL_diff hL_exp hw_ball]
    rw [logDeriv_apply]
    exact hpoint w hw
  intro z hz
  have hz_le : ‖z‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz_le hρ1
  -- The mean value inequality on the convex closed disc bounds `L z - L 0`.
  have hL_bound : ‖L z - L 0‖ ≤ ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)) := by
    have h := (_root_.convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
      (C := (4 + 2 * ρ) / (1 - ρ ^ 2)) (f := L)
      (fun w hw => (hL_an w (closedBall_subset_ball hρ1 hw)).differentiableAt)
      hL_deriv_bound (mem_closedBall_self hρ0.le) hz
    calc
      ‖L z - L 0‖ ≤ ((4 + 2 * ρ) / (1 - ρ ^ 2)) * ‖z - 0‖ := h
      _ = ((4 + 2 * ρ) / (1 - ρ ^ 2)) * ‖z‖ := by rw [sub_zero]
      _ ≤ ((4 + 2 * ρ) / (1 - ρ ^ 2)) * ρ :=
        mul_le_mul_of_nonneg_left hz_le hKρ_nonneg
      _ = ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)) := by ring
  have hLz_re : (L z).re ≤ (L 0).re + ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)) := by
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
    Real.exp (L z).re ≤ Real.exp ((L 0).re + ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2))) :=
      Real.exp_le_exp.mpr hLz_re
    _ = Real.exp (L 0).re * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2))) := Real.exp_add _ _
    _ = ‖deriv f 0‖ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2))) := by rw [hL0_exp]

/-- **Coarse growth bound for univalent functions on the unit disc.** For every `ρ < 1` there is
`C(ρ) > 0` such that every injective holomorphic `F : 𝔻 → ℂ` satisfies
`‖F z - F 0‖ ≤ C(ρ) ‖deriv F 0‖` for all `z ∈ closedBall 0 ρ`. This is a growth estimate and is
translation-invariant: no normalization `F 0 = 0` is required. -/
theorem univalentGrowthBound :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) →
        Set.InjOn F (Metric.ball 0 1) →
        ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖F z - F 0‖ ≤ C * ‖deriv F 0‖ := by
  intro ρ hρ0 hρ1
  let C : ℝ := ρ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)))
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro F hF hinj z hz
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hbound := norm_deriv_le_of_mem_closedBall hF_an hinj hρ0 hρ1
  have hconv := (_root_.convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
    (C := ‖deriv F 0‖ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)))) (f := F)
    (fun w hw => hF.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hρ1 hw)))
    hbound (mem_closedBall_self hρ0.le) hz
  have hz_le : ‖z‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hz
  calc
    ‖F z - F 0‖ ≤
        (‖deriv F 0‖ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)))) * ‖z - 0‖ := hconv
    _ = (‖deriv F 0‖ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)))) * ‖z‖ := by rw [sub_zero]
    _ ≤ (‖deriv F 0‖ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)))) * ρ :=
        mul_le_mul_of_nonneg_left hz_le (by positivity)
    _ = C * ‖deriv F 0‖ := by
        dsimp only [C]
        ring

end TauCeti

end

end
