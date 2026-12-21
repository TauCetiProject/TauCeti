/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Jensen's inequality on a closed ball for an additive Haar measure

For a function `f : E → F` supported almost everywhere in the closed ball `closedBall x₀ r` of a
finite-dimensional real normed space `E` with an additive Haar measure `μ`, and `q ≥ 1`, Jensen's
inequality bounds `‖∫ x, f x ∂μ‖ ^ q` by `μ.real (closedBall x₀ r) ^ (q - 1) * ∫ x, ‖f x‖ ^ q ∂μ`.
Expressing `μ.real (closedBall x₀ r)` as `r ^ d * μ.real (ball 0 1)` yields the scaled form below.

## Main statements

* `TauCeti.mul_norm_integral_rpow_le_integral_norm_rpow`: Jensen's inequality on `closedBall x₀ r`
  for any finite-dimensional real normed space `E`, any real normed space `F`, any additive Haar
  measure `μ`, any centre `x₀`, and any real radius `r`.

## Provenance

Adapted from `ball_volume_mass_bound` and `radius_mass_bound` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/NonlinearWave/SmallData/Holder.lean`, Apache-2.0. Generalized to any
finite-dimensional real normed space `E`, any real normed space `F`, any additive Haar measure,
any centre `x₀`, any real radius `r`, and `IntegrableOn` with almost-everywhere support.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Module

/-- The case of `mul_norm_integral_rpow_le_integral_norm_rpow` when `f` vanishes almost
everywhere. -/
private theorem mul_norm_integral_rpow_le_of_ae_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {r q : ℝ} (hq : 1 ≤ q)
    (hf : f =ᵐ[μ] 0) :
    μ.real (ball (0 : E) 1) ^ (1 - q) * r ^ (-((finrank ℝ E : ℝ) * (q - 1))) *
      ‖∫ x, f x ∂μ‖ ^ q ≤ ∫ x, ‖f x‖ ^ q ∂μ := by
  have hq0 : q ≠ 0 := by linarith
  have h1 : ∫ x, f x ∂μ = 0 := by
    simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hf
  have h2 : ∫ x, ‖f x‖ ^ q ∂μ = 0 := by
    have hae : (fun x ↦ ‖f x‖ ^ q) =ᵐ[μ] 0 := hf.mono fun x hx ↦ by simp [hx, hq0]
    simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hae
  rw [h1, h2, norm_zero, Real.zero_rpow hq0, mul_zero]

/-- If `‖f‖ ^ q` is integrable on a set of finite measure and `1 ≤ q`, then `‖f‖` is integrable
there. -/
private theorem integrableOn_norm_of_rpow {E F : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup F] {s : Set E} {f : E → F} {q : ℝ} (hq : 1 ≤ q) (hs : μ s ≠ ⊤)
    (hfp : IntegrableOn (fun x ↦ ‖f x‖ ^ q) s μ) : IntegrableOn (fun x ↦ ‖f x‖) s μ := by
  have hq0 : 0 < q := by linarith
  refine Integrable.mono' (g := fun x ↦ 1 + ‖f x‖ ^ q)
    ((integrableOn_const hs).add hfp) ?_ (ae_of_all _ fun x ↦ ?_)
  · have heq : (fun x ↦ ‖f x‖) = fun x ↦ (‖f x‖ ^ q) ^ q⁻¹ :=
      funext fun x ↦ (Real.rpow_rpow_inv (norm_nonneg _) hq0.ne').symm
    rw [heq]
    exact (continuous_id.rpow_const fun _ ↦ Or.inr (inv_nonneg.2 hq0.le)).comp_aestronglyMeasurable
      hfp.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (norm_nonneg _)]
    rcases le_total ‖f x‖ 1 with h | h
    · linarith [Real.rpow_nonneg (norm_nonneg (f x)) q]
    · have := Real.rpow_le_rpow_of_exponent_le h hq
      rw [Real.rpow_one] at this
      linarith

/-- The positive-radius case of `mul_norm_integral_rpow_le_integral_norm_rpow`. -/
private theorem mul_norm_integral_rpow_le_of_pos {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} {r q : ℝ} (hr : 0 < r) (hq : 1 ≤ q)
    (hfp : IntegrableOn (fun x ↦ ‖f x‖ ^ q) (closedBall x₀ r) μ)
    (hs : ∀ᵐ x ∂μ, x ∉ closedBall x₀ r → f x = 0) :
    μ.real (ball (0 : E) 1) ^ (1 - q) * r ^ (-((finrank ℝ E : ℝ) * (q - 1))) *
      ‖∫ x, f x ∂μ‖ ^ q ≤ ∫ x, ‖f x‖ ^ q ∂μ := by
  have hq0 : 0 < q := by linarith
  have hμ0 : μ (closedBall x₀ r) ≠ 0 := (measure_closedBall_pos μ _ hr).ne'
  have hμ : μ (closedBall x₀ r) ≠ ⊤ := (isCompact_closedBall x₀ r).measure_lt_top.ne
  have hV : 0 < μ.real (closedBall x₀ r) := ENNReal.toReal_pos hμ0 hμ
  have hgc : Continuous fun y : ℝ ↦ y ^ q := continuous_id.rpow_const fun _ ↦ Or.inr hq0.le
  have hj := (convexOn_rpow hq).map_set_average_le (μ := μ) (t := closedBall x₀ r)
    (f := fun x ↦ ‖f x‖) hgc.continuousOn isClosed_Ici hμ0 hμ
    (ae_of_all _ fun x ↦ norm_nonneg (f x)) (integrableOn_norm_of_rpow hq hμ hfp) hfp
  simp only [setAverage_eq, smul_eq_mul] at hj
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (hs.mono fun x hx h ↦ by simp [hx h]),
    setIntegral_eq_integral_of_ae_compl_eq_zero (hs.mono fun x hx h ↦ by
      simp [hx h, Real.zero_rpow hq0.ne'])] at hj
  have hpow : μ.real (closedBall x₀ r) ^ (1 - q) =
      μ.real (ball (0 : E) 1) ^ (1 - q) * r ^ (-((finrank ℝ E : ℝ) * (q - 1))) := by
    rw [Measure.addHaar_real_closedBall μ x₀ hr.le,
      Real.mul_rpow (by positivity) measureReal_nonneg, ← Real.rpow_natCast r,
      ← Real.rpow_mul hr.le, mul_comm (r ^ _), show (finrank ℝ E : ℝ) * (1 - q) =
        -((finrank ℝ E : ℝ) * (q - 1)) by ring]
  have hI : 0 ≤ ∫ x, ‖f x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← hpow]
  calc μ.real (closedBall x₀ r) ^ (1 - q) * ‖∫ x, f x ∂μ‖ ^ q
      ≤ μ.real (closedBall x₀ r) ^ (1 - q) * (∫ x, ‖f x‖ ∂μ) ^ q := by
        gcongr
        exact norm_integral_le_integral_norm f
    _ = μ.real (closedBall x₀ r) *
          ((μ.real (closedBall x₀ r))⁻¹ * ∫ x, ‖f x‖ ∂μ) ^ q := by
        rw [Real.mul_rpow (inv_nonneg.2 hV.le) hI, Real.inv_rpow hV.le, Real.rpow_sub hV,
          Real.rpow_one]
        ring
    _ ≤ μ.real (closedBall x₀ r) *
          ((μ.real (closedBall x₀ r))⁻¹ * ∫ x, ‖f x‖ ^ q ∂μ) :=
        mul_le_mul_of_nonneg_left hj hV.le
    _ = ∫ x, ‖f x‖ ^ q ∂μ := mul_inv_cancel_left₀ hV.ne' _

/-- **Jensen's inequality on a closed ball.** For a function `f : E → F` supported almost
everywhere in `closedBall x₀ r` with `‖f‖ ^ q` integrable on `closedBall x₀ r`, and `q ≥ 1`,
`μ.real (ball 0 1) ^ (1 - q) * r ^ (-d * (q - 1)) * ‖∫ f‖ ^ q ≤ ∫ ‖f‖ ^ q`. -/
theorem mul_norm_integral_rpow_le_integral_norm_rpow {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} {r q : ℝ} (hq : 1 ≤ q)
    (hfp : IntegrableOn (fun x ↦ ‖f x‖ ^ q) (closedBall x₀ r) μ)
    (hs : ∀ᵐ x ∂μ, x ∉ closedBall x₀ r → f x = 0) :
    μ.real (ball (0 : E) 1) ^ (1 - q) * r ^ (-((finrank ℝ E : ℝ) * (q - 1))) *
      ‖∫ x, f x ∂μ‖ ^ q ≤ ∫ x, ‖f x‖ ^ q ∂μ := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · refine mul_norm_integral_rpow_le_of_ae_zero hq (hs.mono fun x hx ↦ ?_)
    exact hx (by simp [closedBall_eq_empty.2 hr])
  · rcases subsingleton_or_nontrivial E with hE | hE
    · have hdim : finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
      have hball : ball (0 : E) 1 = univ := eq_univ_of_forall fun x ↦ by
        simp [Subsingleton.elim x 0]
      have hfconst : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
      have hV : 0 < μ.real (ball (0 : E) 1) :=
        ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
      have hnorm : ‖∫ x, f x ∂μ‖ ≤ μ.real (ball (0 : E) 1) * ‖f 0‖ := by
        refine (norm_integral_le_integral_norm f).trans_eq ?_
        rw [hfconst, integral_const, smul_eq_mul, ← hball]
      rw [hdim, Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one]
      calc μ.real (ball (0 : E) 1) ^ (1 - q) * ‖∫ x, f x ∂μ‖ ^ q
          ≤ μ.real (ball (0 : E) 1) ^ (1 - q) * (μ.real (ball (0 : E) 1) * ‖f 0‖) ^ q := by
            gcongr
        _ = μ.real (ball (0 : E) 1) * ‖f 0‖ ^ q := by
            rw [Real.mul_rpow measureReal_nonneg (norm_nonneg _), ← mul_assoc,
              ← Real.rpow_add hV, show 1 - q + q = 1 by ring, Real.rpow_one]
        _ = ∫ x, ‖f x‖ ^ q ∂μ := by rw [hfconst, integral_const, smul_eq_mul, ← hball]
    · have hnull : μ (closedBall x₀ 0) = 0 := by
        rw [Measure.addHaar_closedBall μ x₀ le_rfl, zero_pow Module.finrank_pos.ne',
          ENNReal.ofReal_zero, zero_mul]
      refine mul_norm_integral_rpow_le_of_ae_zero hq ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, hs] with x hx hfx
      exact hfx hx
  · exact mul_norm_integral_rpow_le_of_pos hr hq hfp hs

end TauCeti
