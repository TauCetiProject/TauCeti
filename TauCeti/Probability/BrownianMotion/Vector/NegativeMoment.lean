/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct

import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.SymmetricConvexComparison
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.HeatKernel
import TauCeti.Probability.Distributions.Gaussian.PrekopaLeindler
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.HasLaw

/-!
# Negative moments of Brownian motion and the inverse radius

Let `W` be a standard Brownian motion in a real inner-product space `E` of finite dimension `d`, let
`x : E` be a starting point and `0 < s < d`. This file proves

`𝔼 ‖x + W t‖ ^ (-s) ≤ t ^ (-s / 2) * ∫ z, ‖z‖ ^ (-s) ∂stdGaussian E` for `t > 0`,

with a finite constant that does not depend on `x`; there is equality at `x = 0`. Hence
`‖x + W t‖ ^ (-s)` is integrable, and its expectation tends to zero as `t → ∞`,
uniformly in `x`. For `s = 1` and `d = 3` this is the inverse radius of three-dimensional Brownian
motion. A martingale has constant expectation, so for `x ≠ 0` the process `‖x + W t‖⁻¹` is not a
martingale, although `x ↦ ‖x‖⁻¹` is harmonic away from the origin.

The bound is first proved for lower Lebesgue integrals of the extended power `‖x + W t‖ₑ ^ (-s)`,
which is `∞` where `x + W t = 0`; the real power is `0` there. Each strict superlevel set of
`z ↦ ‖z‖ₑ ^ (-s)` is an open ball about the origin, the whole space or empty. By Anderson's
inequality the bound therefore reduces to the starting point zero, where it is Brownian scaling.

## Main results

* `TauCeti.Probability.IsPreBrownian.lintegral_comp_add_left_le`: among all starting points, the
  origin maximizes the expectation of an even function with convex superlevel sets.
* `TauCeti.Probability.IsPreBrownian.lintegral_enorm_add_rpow_neg_le`: the bound for the lower
  Lebesgue integral of `‖x + W t‖ₑ ^ (-s)`, for all `s ≥ 0` and `t ≥ 0`.
* `TauCeti.Probability.IsPreBrownian.integral_norm_add_rpow_neg_le`: the bound above, for
  `0 ≤ s < d` and `t > 0`.
* `TauCeti.Probability.IsPreBrownian.integrable_norm_add_rpow`: every real power of the radius with
  exponent greater than `-d` is integrable. At positive times and in positive dimension no other
  power is, by `TauCeti.Probability.IsPreBrownian.integrable_norm_add_rpow_iff`.
* `TauCeti.Probability.IsPreBrownian.tendstoUniformly_integral_norm_add_rpow_neg`: the negative
  moments of order less than `d` tend to zero, uniformly in the starting point.
* `TauCeti.Probability.IsPreBrownian.integrable_inv_norm_add` and
  `TauCeti.Probability.IsPreBrownian.tendsto_integral_inv_norm_add`: in dimension at least two, the
  inverse radius is integrable and its expectation tends to zero.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999),
  Chapter V.
* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set and
  some probability inequalities*, Proc. Amer. Math. Soc. **6** (1955), 170–176.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability.IsPreBrownian

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : ℝ≥0 → Ω → E}

/-- **Anderson's inequality for Brownian motion at a fixed time.** For a measurable, even
`f : E → ℝ≥0∞` with convex strict superlevel sets, the expectation of `f (x + W t)` is largest at
the starting point `x = 0`. -/
theorem lintegral_comp_add_left_le (hW : IsPreBrownian W P) {f : E → ℝ≥0∞} (hf : Measurable f)
    (hfc : ∀ c, Convex ℝ {x | c < f x}) (hfe : f.Even) (x : E) (t : ℝ≥0) :
    ∫⁻ ω, f (x + W t ω) ∂P ≤ ∫⁻ ω, f (W t ω) ∂P := by
  have hlaw := hW.hasLaw_eval t
  set ν := (stdGaussian E).map (fun z : E ↦ √(t : ℝ) • z)
  have hPL ⦃θ : ℝ⦄ (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : ν.HasPrekopaLeindler θ :=
    (hasPrekopaLeindler_stdGaussian E hθ₀ hθ₁).map _ ⟨by fun_prop, rfl⟩ fun y z ↦ by
      simp only [smul_add, smul_comm (√(t : ℝ))]
  have hneg : ν.IsNegInvariant := by
    have : IsGaussian ν := hlaw.map_eq ▸ (hW.hasGaussianLaw_eval t).isGaussian_map
    exact ⟨IsGaussian.map_neg_eq_self ν (hlaw.integral_eq ▸ hW.integral_eval t)⟩
  rw [hlaw.lintegral_comp hf.aemeasurable,
    hlaw.lintegral_comp (f := fun z ↦ f (x + z)) (hf.comp (measurable_const_add x)).aemeasurable]
  exact lintegral_comp_add_left_le_lintegral hPL hf hfc hfe x

/-- **Negative moments of Brownian motion.** For `s ≥ 0`, every starting point `x` and every
time `t ≥ 0`, the lower Lebesgue integral of `‖x + W t‖ₑ ^ (-s)` is at most `t ^ (-s / 2)` times
that of `‖z‖ₑ ^ (-s)` for a standard Gaussian vector `z`. All powers are taken in `ℝ≥0∞`; for
`t = 0` and `s > 0` the right side is `∞`. In positive dimension the Gaussian integral is finite
exactly when `s` is less than the dimension
(`TauCeti.Probability.lintegral_enorm_rpow_stdGaussian_lt_top_iff`). -/
theorem lintegral_enorm_add_rpow_neg_le (hW : IsPreBrownian W P) {s : ℝ} (hs : 0 ≤ s) (x : E)
    (t : ℝ≥0) :
    ∫⁻ ω, ‖x + W t ω‖ₑ ^ (-s) ∂P ≤
      (t : ℝ≥0∞) ^ (-s / 2) * ∫⁻ z, ‖z‖ₑ ^ (-s) ∂stdGaussian E := by
  -- The superlevel sets are convex: the norm is convex and `r ↦ r ^ (-s)` is antitone in `ℝ≥0∞`.
  have hconv (c : ℝ≥0∞) : Convex ℝ {z : E | c < ‖z‖ₑ ^ (-s)} := by
    have hanti : Antitone fun r : ℝ ↦ ENNReal.ofReal r ^ (-s) := fun a b hab ↦ by
      simp only [ENNReal.rpow_neg]
      gcongr
    simpa using QuasiconcaveOn.convex_gt
      ((convexOn_univ_norm (E := E)).quasiconvexOn.antitone_comp hanti) c
  refine (hW.lintegral_comp_add_left_le (f := fun z ↦ ‖z‖ₑ ^ (-s)) (by fun_prop) hconv
    (fun z ↦ by simp) x t).trans_eq ?_
  have ht : edist t 0 = (t : ℝ≥0∞) := by simp [eDist_nnDist, NNReal.nnDist_eq]
  rw [← ht, ← hW.lintegral_edist_rpow 0 t (-s)]
  refine lintegral_congr_ae ?_
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
  simp [hω]

omit [FiniteDimensional ℝ E] in
/-- At a positive time, the negative moments of Brownian motion of order less than the dimension
are finite, as lower Lebesgue integrals. -/
private theorem lintegral_enorm_add_rpow_neg_ne_top (hW : IsPreBrownian W P) {s : ℝ} (hs : 0 ≤ s)
    (hsE : s < Module.finrank ℝ E) (x : E) {t : ℝ≥0} (ht : t ≠ 0) :
    ∫⁻ ω, ‖x + W t ω‖ₑ ^ (-s) ∂P ≠ ∞ := by
  have hE : 0 < Module.finrank ℝ E := by exact_mod_cast hs.trans_lt hsE
  have : FiniteDimensional ℝ E := .of_finrank_pos hE
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero (by simpa using ht) ENNReal.coe_ne_top)
    ((lintegral_enorm_rpow_stdGaussian_lt_top_iff E hE _).2 (neg_lt_neg hsE)).ne)
    (hW.lintegral_enorm_add_rpow_neg_le hs x t)

/-- Every real power of the distance `‖x + W t‖` to the origin with exponent greater than `-d` is
integrable, where `d` is the dimension of `E`. At `t = 0` this distance is almost surely
`‖x‖`; for `x = 0` and a negative exponent its power is `0`, by the convention for real powers. -/
theorem integrable_norm_add_rpow (hW : IsPreBrownian W P) {q : ℝ}
    (hq : -(Module.finrank ℝ E : ℝ) < q) (x : E) (t : ℝ≥0) :
    Integrable (fun ω ↦ ‖x + W t ω‖ ^ q) P := by
  have := hW.isProbabilityMeasure
  rcases eq_or_ne t 0 with rfl | ht
  · refine (integrable_const (‖x‖ ^ q)).congr ?_
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    simp [hω]
  have hm : AEMeasurable (fun ω ↦ x + W t ω) P := (hW.aemeasurable t).const_add x
  rcases le_or_gt 0 q with hq0 | hq0
  · have hW' : MemLp (W t) (ENNReal.ofReal q) P :=
      (hW.hasGaussianLaw_eval t).memLp ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq0] using ((memLp_const x).add hW').integrable_norm_rpow'
  · have h := hW.lintegral_enorm_add_rpow_neg_ne_top (s := -q) (by linarith) (by linarith) x ht
    rw [neg_neg] at h
    simpa [← ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top (hm.eNorm.pow_const q) h

/-- **Integrability of the powers of the radius.** At a positive time, the real power
`‖x + W t‖ ^ q` of the distance to the origin is integrable exactly if `q` is greater than `-d`,
where `d` is the dimension of `E`, unless `E` is the zero space. -/
theorem integrable_norm_add_rpow_iff [Nontrivial E] (hW : IsPreBrownian W P) {q : ℝ} (x : E)
    {t : ℝ≥0} (ht : t ≠ 0) :
    Integrable (fun ω ↦ ‖x + W t ω‖ ^ q) P ↔ -(Module.finrank ℝ E : ℝ) < q := by
  refine ⟨fun h ↦ ?_, fun hq ↦ hW.integrable_norm_add_rpow hq x t⟩
  have ht0 : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
  have hm : Measurable fun z : E ↦ ‖x + z‖ ^ q := by fun_prop
  have hK : Continuous (heatKernel (t / 2) : E → ℝ) := (contDiff_heatKernel _ (k := 0)).continuous
  have h1 := ((hW.hasLaw_eval t).integrable_comp_iff hm.aestronglyMeasurable).1 h
  rw [map_sqrt_smul_stdGaussian_eq_withDensity_heatKernel ht0,
    MeasureTheory.integrable_withDensity_ofReal_iff hK.aemeasurable
      (.of_forall fun z ↦ (heatKernel_pos (half_pos ht0) z).le)] at h1
  -- the density is bounded below near `-x`, so the power is integrable there for Lebesgue measure
  have h2 := (h1.integrableOn (s := closedBall (-x) 1)).continuousOn_mul
    (hK.continuousOn.inv₀ fun z _ ↦ (heatKernel_pos (half_pos ht0) z).ne')
    (isCompact_closedBall _ _)
  have h3 : IntegrableOn (fun z : E ↦ ‖-x - z‖ ^ q) (ball (-x) 1) := by
    refine (h2.mono_set ball_subset_closedBall).congr_fun (fun z _ ↦ ?_) measurableSet_ball
    have hp := heatKernel_pos (half_pos ht0) z
    simp only [smul_eq_mul, Pi.inv_apply]
    rw [inv_mul_cancel_left₀ hp.ne', ← neg_add', norm_neg]
  exact (integrableOn_norm_rpow_ball_iff one_pos).1
    ((integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball _).1 h3)

/-- **Decay of negative moments.** For `0 ≤ s < d`, where `d` is the dimension of `E`, and `t > 0`,
the expectation of `‖x + W t‖ ^ (-s)` is at most `t ^ (-s / 2)` times the corresponding moment of a
standard Gaussian vector, whatever the starting point `x`. -/
theorem integral_norm_add_rpow_neg_le (hW : IsPreBrownian W P) {s : ℝ} (hs : 0 ≤ s)
    (hsE : s < Module.finrank ℝ E) (x : E) {t : ℝ≥0} (ht : t ≠ 0) :
    ∫ ω, ‖x + W t ω‖ ^ (-s) ∂P ≤ (t : ℝ) ^ (-s / 2) * ∫ z, ‖z‖ ^ (-s) ∂stdGaussian E := by
  have hE : 0 < Module.finrank ℝ E := by exact_mod_cast hs.trans_lt hsE
  have hγ := (lintegral_enorm_rpow_stdGaussian_lt_top_iff E hE _).2 (neg_lt_neg hsE)
  have hP := hW.lintegral_enorm_add_rpow_neg_ne_top hs hsE x ht
  -- A real power of the norm is the real part of the extended one, also at the origin.
  have hmP : AEMeasurable (fun ω ↦ ‖x + W t ω‖ₑ ^ (-s)) P :=
    ((hW.aemeasurable t).const_add x).eNorm.pow_const _
  have hmγ : AEMeasurable (fun z : E ↦ ‖z‖ₑ ^ (-s)) (stdGaussian E) := by fun_prop
  have hIP : ∫ ω, ‖x + W t ω‖ ^ (-s) ∂P = (∫⁻ ω, ‖x + W t ω‖ₑ ^ (-s) ∂P).toReal := by
    simpa [← ENNReal.toReal_rpow] using integral_toReal hmP (ae_lt_top' hmP hP)
  have hIγ : ∫ z, ‖z‖ ^ (-s) ∂stdGaussian E = (∫⁻ z, ‖z‖ₑ ^ (-s) ∂stdGaussian E).toReal := by
    simpa [← ENNReal.toReal_rpow] using integral_toReal hmγ (ae_lt_top' hmγ hγ.ne)
  have htr : (t : ℝ) ^ (-s / 2) = ((t : ℝ≥0∞) ^ (-s / 2)).toReal := by
    rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal]
  rw [hIP, hIγ, htr, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero (by simpa using ht) ENNReal.coe_ne_top) hγ.ne)
    (hW.lintegral_enorm_add_rpow_neg_le hs x t)

omit [FiniteDimensional ℝ E] in
/-- For `0 < s < d`, where `d` is the dimension of `E`, the expectation of `‖x + W t‖ ^ (-s)` tends
to zero as `t → ∞`, uniformly in the starting point `x`. -/
theorem tendstoUniformly_integral_norm_add_rpow_neg (hW : IsPreBrownian W P) {s : ℝ} (hs : 0 < s)
    (hsE : s < Module.finrank ℝ E) :
    TendstoUniformly (fun (t : ℝ≥0) (x : E) ↦ ∫ ω, ‖x + W t ω‖ ^ (-s) ∂P) 0 atTop := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by exact_mod_cast hs.trans hsE)
  have hlim : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) ^ (-s / 2) * ∫ z, ‖z‖ ^ (-s) ∂stdGaussian E) atTop
      (𝓝 0) := by
    simpa [neg_div] using ((tendsto_rpow_neg_atTop (half_pos hs)).comp
      (NNReal.tendsto_coe_atTop.2 tendsto_id)).mul_const (∫ z, ‖z‖ ^ (-s) ∂stdGaussian E)
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [hlim.eventually_lt_const hε, eventually_ne_atTop 0] with t htε ht x
  have h0 : 0 ≤ ∫ ω, ‖x + W t ω‖ ^ (-s) ∂P := integral_nonneg fun _ ↦ by positivity
  simpa [abs_of_nonneg h0] using (hW.integral_norm_add_rpow_neg_le hs.le hsE x ht).trans_lt htε

omit [FiniteDimensional ℝ E] in
/-- **The inverse radius is integrable.** In dimension at least two, and in particular in dimension
three, `‖x + W t‖⁻¹` is integrable at every time, for every starting point `x`. -/
theorem integrable_inv_norm_add (hW : IsPreBrownian W P) (hE : 1 < Module.finrank ℝ E) (x : E)
    (t : ℝ≥0) : Integrable (fun ω ↦ ‖x + W t ω‖⁻¹) P := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (zero_lt_one.trans hE)
  simpa [Real.rpow_neg_one] using hW.integrable_norm_add_rpow (q := -1)
    (neg_lt_neg (by exact_mod_cast hE)) x t

omit [FiniteDimensional ℝ E] in
/-- **The expected inverse radius tends to zero.** In dimension at least two, and in particular in
dimension three, `𝔼 ‖x + W t‖⁻¹` tends to zero as `t → ∞`, for every starting point `x`. -/
theorem tendsto_integral_inv_norm_add (hW : IsPreBrownian W P) (hE : 1 < Module.finrank ℝ E)
    (x : E) : Tendsto (fun t : ℝ≥0 ↦ ∫ ω, ‖x + W t ω‖⁻¹ ∂P) atTop (𝓝 0) := by
  simpa [Real.rpow_neg_one] using
    (hW.tendstoUniformly_integral_norm_add_rpow_neg one_pos (by exact_mod_cast hE)).tendsto_at x

end TauCeti.Probability.IsPreBrownian
