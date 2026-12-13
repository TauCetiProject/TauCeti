/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The Thomas and Matérn cluster kernels

A Neyman–Scott process places around each point `c` of a Poisson process of parents a Poisson
number of offspring, scattered with a density `k(· - c)`. Its second product density involves the
self-convolution `∫ k(x - z) k(y - z) dz` of the kernel. This file computes it for the two
classical kernels on `ℝᵈ` (as `EuclideanSpace ℝ (Fin d)`):

* the **Thomas kernel** `thomasKernel d σ`, the density `(2πσ²)^(-d/2) exp(-‖x‖²/(2σ²))` of the
  normal law `N(0, σ² I_d)`, whose self-convolution is the density of `N(0, 2σ² I_d)`;
* the **Matérn cluster kernel** `maternClusterKernel d R`, the uniform density on the ball of
  radius `R`, whose self-convolution at `(x, y)` is the volume of the lens
  `B(x, R) ∩ B(y, R)` divided by `|B(0, R)|²`.

Both identities hold for all parameters. For `σ = 0` the Thomas kernel is `0` for `d ≥ 1` and
`1` for `d = 0`, by the conventions `0 ^ t = 0` for `t ≠ 0` and `t / 0 = 0`; for `R ≤ 0` the ball
is empty and both sides of the Matérn identity are `0`.

## Main definitions

* `TauCeti.Probability.thomasKernel d σ`: the Thomas kernel.
* `TauCeti.Probability.maternClusterKernel d R`: the Matérn cluster kernel.

## Main results

* `TauCeti.Probability.lintegral_thomasKernel_mul`: the convolution of two Thomas kernels.
* `TauCeti.Probability.lintegral_maternClusterKernel_mul`: the convolution of two Matérn cluster
  kernels.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Example 5.3.
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its
  Applications*, 3rd ed., Wiley, 2013, Example 5.5, (5.50)–(5.52), p. 173.
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace TauCeti.Probability

/-- The **Thomas kernel**, the density `(2πσ²)^(-d/2) exp(-‖x‖²/(2σ²))` of the normal law
`N(0, σ² I_d)` on `ℝᵈ`. -/
noncomputable def thomasKernel (d : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * exp (-‖x‖ ^ 2 / (2 * σ ^ 2)))

/-- The Thomas kernel is the normal density. -/
theorem thomasKernel_def (d : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    thomasKernel d σ x =
      ENNReal.ofReal ((2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * exp (-‖x‖ ^ 2 / (2 * σ ^ 2))) :=
  (rfl)

/-- The **Matérn cluster kernel**, the uniform density on the ball of radius `R` in `ℝᵈ`. -/
noncomputable def maternClusterKernel (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator 1 x

/-- The Matérn cluster kernel is the normalized indicator of the ball. -/
theorem maternClusterKernel_def (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    maternClusterKernel d R x = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator 1 x :=
  (rfl)

/-- **Convolution of Thomas kernels**: `∫ k(x - z) k(y - z) dz` is the density of
`N(0, 2σ² I_d)` at `x - y`, `(4πσ²)^(-d/2) exp(-‖x - y‖²/(4σ²))`. For `σ = 0` both sides are
`0` if `d ≥ 1` and `1` if `d = 0`. -/
theorem lintegral_thomasKernel_mul {d : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z, thomasKernel d σ (x - z) * thomasKernel d σ (y - z) =
      ENNReal.ofReal ((4 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * exp (-‖x - y‖ ^ 2 / (4 * σ ^ 2))) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h := (PiLp.volume_preserving_toLp (ι := Fin 0)).measure_preimage
        (s := (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))) MeasurableSet.univ.nullMeasurableSet
      rw [Set.preimage_univ, volume_pi, Measure.pi_of_empty] at h
      simp [thomasKernel_def, ← h]
    · have h0 : -(d : ℝ) / 2 ≠ 0 := by
        have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        intro h; linarith [div_eq_zero_iff.mp h]
      simp [thomasKernel_def, zero_rpow h0]
  set c := (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2)
  set E := exp (-‖x - y‖ ^ 2 / (4 * σ ^ 2))
  set m : EuclideanSpace ℝ (Fin d) := (2 : ℝ)⁻¹ • (x + y) with hm
  clear_value m
  have hb : 0 < (σ ^ 2)⁻¹ := by positivity
  have hpt (z : EuclideanSpace ℝ (Fin d)) :
      thomasKernel d σ (x - z) * thomasKernel d σ (y - z) =
        ENNReal.ofReal (c * c * E * exp (-(σ ^ 2)⁻¹ * ‖z - m‖ ^ 2)) := by
    rw [thomasKernel_def, thomasKernel_def, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpar : ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 = ‖x - y‖ ^ 2 / 2 + 2 * ‖z - m‖ ^ 2 := by
      have h := parallelogram_law_with_norm ℝ (x - z) (y - z)
      rw [show x - z + (y - z) = (-2 : ℝ) • (z - m) by rw [hm]; module, norm_smul,
        show x - z - (y - z) = x - y by abel, Real.norm_eq_abs, abs_neg, abs_two] at h
      linear_combination (-1 / 2 : ℝ) * h
    have e : -‖x - z‖ ^ 2 / (2 * σ ^ 2) + -‖y - z‖ ^ 2 / (2 * σ ^ 2) =
        -‖x - y‖ ^ 2 / (4 * σ ^ 2) + -(σ ^ 2)⁻¹ * ‖z - m‖ ^ 2 := by
      rw [show -‖x - z‖ ^ 2 / (2 * σ ^ 2) + -‖y - z‖ ^ 2 / (2 * σ ^ 2) =
        -(‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) / (2 * σ ^ 2) by ring, hpar]
      field_simp
      ring
    rw [mul_mul_mul_comm, ← exp_add, e, exp_add]
    ring
  simp_rw [hpt]
  rw [lintegral_sub_right_eq_self
    (fun z ↦ ENNReal.ofReal (c * c * E * exp (-(σ ^ 2)⁻¹ * ‖z‖ ^ 2))) m]
  have hI := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hb
  have hint : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦ exp (-(σ ^ 2)⁻¹ * ‖z‖ ^ 2) :=
    Integrable.of_integral_ne_zero (by rw [hI]; exact (rpow_pos_of_pos (by positivity) _).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (ae_of_all _ fun z ↦ by positivity), integral_const_mul, hI, finrank_euclideanSpace_fin]
  congr 1
  have hP : 0 < π * σ ^ 2 := by positivity
  have key : (π * σ ^ 2) ^ (-(d : ℝ) / 2) * (π * σ ^ 2) ^ ((d : ℝ) / 2) = 1 := by
    rw [← rpow_add hP, neg_div, neg_add_cancel, rpow_zero]
  have hcc : c * c = (4 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * (π * σ ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [← mul_rpow (by positivity) (by positivity), ← mul_rpow (by positivity) hP.le]
    ring_nf
  rw [div_inv_eq_mul, hcc]
  linear_combination ((4 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * E) * key

/-- **Convolution of Matérn cluster kernels**: `∫ k(x - z) k(y - z) dz` is the volume of the lens
`B(x, R) ∩ B(y, R)` divided by `|B(0, R)|²`. -/
theorem lintegral_maternClusterKernel_mul {d : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z, maternClusterKernel d R (x - z) * maternClusterKernel d R (y - z) =
      volume (Metric.ball x R ∩ Metric.ball y R) /
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ^ 2 := by
  set c := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹
  have h (z : EuclideanSpace ℝ (Fin d)) :
      maternClusterKernel d R (x - z) * maternClusterKernel d R (y - z) =
        (Metric.ball x R ∩ Metric.ball y R).indicator (fun _ ↦ c * c) z := by
    have hmem (w : EuclideanSpace ℝ (Fin d)) : w - z ∈ Metric.ball 0 R ↔ z ∈ Metric.ball w R := by
      rw [mem_ball_zero_iff, mem_ball_iff_norm']
    simp only [maternClusterKernel_def, Set.indicator, hmem, Set.mem_inter_iff, Pi.one_apply]
    split_ifs <;> simp_all [c] <;> linarith
  simp_rw [h]
  rw [lintegral_indicator (measurableSet_ball.inter measurableSet_ball), setLIntegral_const,
    div_eq_mul_inv, ENNReal.inv_pow, mul_comm, sq]

end TauCeti.Probability
