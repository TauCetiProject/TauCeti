/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.MeasureTheory.Integral.LayerCake.Exp
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.Ball.SmallBallRatio
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Gaussian mass at small metric scales

The mass of `exp (-(d(x,p) / r)^2)`, divided by `r^n`, has a limit determined by the
small-ball volume ratio at `p`. The exponential layer-cake formula expresses this mass as a
weighted integral of balls of radius `r √s`. A global power bound on ball volumes suffices
for dominated convergence.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {X : Type*} [PseudoMetricSpace X]

private theorem gaussianSuperlevel_eq_ball (p : X) {r s : ℝ} (hr : 0 < r) :
    {x | (dist x p / r) ^ 2 < s} = ball p (r * Real.sqrt s) := by
  ext x
  rw [mem_ofPred_eq, mem_ball, ← Real.lt_sqrt (div_nonneg dist_nonneg hr.le), div_lt_iff₀ hr,
    mul_comm]

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Integrating the Gaussian of the distance to `p` amounts to integrating the volumes of
metric balls. The layer variable is the squared distance in units of `r²`. -/
theorem lintegral_gaussian_dist_eq_setLIntegral_ball (μ : Measure X) (p : X)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-((dist x p / r) ^ 2))) ∂μ =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) * μ (ball p (r * Real.sqrt s)) := by
  have h := μ.lintegral_exp_neg_mul_eq_setLIntegral_measure_lt
    (f := fun x ↦ (dist x p / r) ^ 2) (ae_of_all _ fun _ ↦ sq_nonneg _)
    (by fun_prop) (c := 1) one_pos
  rw [show (fun x : X ↦ ENNReal.ofReal (Real.exp (-((dist x p / r) ^ 2)))) =
      (fun x ↦ ENNReal.ofReal (Real.exp (-(1 * (dist x p / r) ^ 2)))) by
      simp only [one_mul], h]
  exact lintegral_congr_ae <| (ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by
    simp only [one_mul, gaussianSuperlevel_eq_ball p hr]

private theorem lintegral_gaussianLevelBound_ne_top (n : ℕ) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    (∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-s)) * (C * ENNReal.ofReal (Real.sqrt s) ^ n)) ≠ ⊤ := by
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ) / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < (n : ℝ) / 2) one_pos (b := 1) one_pos
  simp only [mul_left_comm (ENNReal.ofReal (Real.exp _)) C]
  rw [lintegral_const_mul' _ _ hC]
  apply ENNReal.mul_ne_top hC
  refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr_ae ?_) hint.lintegral_lt_top)
  refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_
  have hs' : 0 < s := hs
  have hpow := Real.pow_sqrt_eq_rpow hs'.le n
  simp only [← ENNReal.ofReal_pow (Real.sqrt_nonneg s), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    hpow, Real.rpow_one, neg_one_mul]
  rw [mul_comm]

/-- A measure with asymptotic ball volume `ω rⁿ` and a global power bound has an asymptotic
Gaussian mass obtained by integrating the same limiting ball volumes. -/
theorem tendsto_lintegral_gaussian_dist_div_pow (μ : Measure X) (p : X) (n : ℕ)
    {ω C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ r > 0, μ (ball p r) ≤ C * ENNReal.ofReal r ^ n)
    (hω : Tendsto (fun r : ℝ ↦ μ (ball p r) / ENNReal.ofReal r ^ n) (𝓝[>] 0) (𝓝 ω)) :
    Tendsto (fun r : ℝ ↦ (∫⁻ x, ENNReal.ofReal (Real.exp (-((dist x p / r) ^ 2))) ∂μ) /
      ENNReal.ofReal r ^ n) (𝓝[>] 0)
      (𝓝 (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) *
        (ω * ENNReal.ofReal (Real.sqrt s) ^ n))) := by
  let F := fun r s : ℝ ↦ ENNReal.ofReal (Real.exp (-s)) *
    (μ (ball p (r * Real.sqrt s)) / ENNReal.ofReal r ^ n)
  have hmeas : ∀ r, Measurable (F r) := by
    intro r
    have hb : Monotone (fun t : ℝ ↦ μ (ball p t)) :=
      fun _ _ h ↦ measure_mono (ball_subset_ball h)
    unfold F
    exact (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s))).mul
      ((hb.measurable.comp (by fun_prop : Measurable fun s : ℝ ↦ r * Real.sqrt s)).div_const _)
  have h := tendsto_lintegral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F)
    (f := fun s ↦ ENNReal.ofReal (Real.exp (-s)) * (ω * ENNReal.ofReal (Real.sqrt s) ^ n))
    (fun s ↦ ENNReal.ofReal (Real.exp (-s)) * (C * ENNReal.ofReal (Real.sqrt s) ^ n))
    (Eventually.of_forall hmeas) ?_ (lintegral_gaussianLevelBound_ne_top n hC) ?_
  · apply h.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    have hne : ENNReal.ofReal r ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'
    rw [lintegral_gaussian_dist_eq_setLIntegral_ball μ p hr, div_eq_mul_inv,
      ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hne)]
    simp only [F, div_eq_mul_inv, mul_assoc]
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro s hs
    have hr0 : 0 < r := hr
    have hsq := Real.sqrt_pos.2 hs
    refine mul_le_mul_right ?_ _
    rw [ENNReal.div_le_iff_le_mul (.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr0).ne'))
      (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
    simpa only [ENNReal.ofReal_mul hr0.le, mul_pow, mul_left_comm, mul_assoc, mul_comm] using
      hbound _ (mul_pos hr0 hsq)
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ENNReal.Tendsto.const_mul
      (μ.tendsto_measure_ball_mul_div_pow p n hω (Real.sqrt_pos.2 hs))
      (Or.inr ENNReal.ofReal_ne_top)

end MeasureTheory.Measure
