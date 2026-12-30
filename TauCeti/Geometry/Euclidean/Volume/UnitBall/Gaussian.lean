/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module


public import TauCeti.Geometry.Euclidean.Volume.UnitBall.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.MeasureTheory.Integral.LayerCake.MetricGaussian.Basic

/-!
# Gaussian normalization using the Euclidean unit ball

Integrating `exp (-s)` against the volume of the Euclidean ball of radius `√s` gives
`π ^ (n / 2)`, the limiting constant in small-scale Gaussian mass asymptotics.
-/

open MeasureTheory Metric Module Set
open scoped ENNReal

namespace TauCeti

/-- The Gaussian layer integral of the Euclidean ball volume is the Gaussian mass. -/
public theorem lintegral_exp_neg_mul_unitBallVolume (n : ℕ) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) *
      (unitBallVolume n * ENNReal.ofReal (Real.sqrt s) ^ n)) =
      ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)) := by
  let V := EuclideanSpace ℝ (Fin n)
  let f : V → ℝ := fun x ↦ Real.exp (-(‖x‖ ^ 2))
  have hdim : finrank ℝ V = n := finrank_euclideanSpace_fin
  have hGaussian : (∫ x : V, f x) = Real.pi ^ ((n : ℝ) / 2) := by
    simpa only [f, neg_one_mul, div_one, hdim] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) (b := 1) one_pos
  have hf : Integrable f :=
    .of_integral_ne_zero (hGaussian ▸ (Real.rpow_pos_of_pos Real.pi_pos _).ne')
  have h := Measure.lintegral_gaussian_dist_eq_setLIntegral_ball
    (volume : Measure V) (0 : V) (r := 1) one_pos
  simp only [dist_zero_right, div_one, one_mul] at h
  calc
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) *
        volume (ball (0 : V) (Real.sqrt s)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [volume_ball_eq_unitBallVolume_mul (0 : V) (Real.sqrt_pos.2 hs),
        finrank_euclideanSpace_fin]
    _ = ∫⁻ x : V, ENNReal.ofReal (f x) := h.symm
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun x ↦ (Real.exp_pos _).le),
        hGaussian]


end TauCeti
