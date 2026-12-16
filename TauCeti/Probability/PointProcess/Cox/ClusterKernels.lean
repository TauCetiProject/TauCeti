/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic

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

Both kernels are measurable, and have total mass `1` when `σ ≠ 0`, respectively `R > 0`. The
Thomas kernel is the heat kernel at time `σ² / 2`, so its convolution is the semigroup identity
`TauCeti.heatKernel_convolution_heatKernel`.

Both convolution identities hold for all parameters. For `σ = 0` the Thomas kernel is `0` for
`d ≥ 1` and `1` for `d = 0`, by the conventions `0 ^ t = 0` for `t ≠ 0` and `t / 0 = 0`; for
`R ≤ 0` the ball is empty and both sides of the Matérn identity are `0`.

## Main definitions

* `TauCeti.Probability.thomasKernel d σ`: the Thomas kernel.
* `TauCeti.Probability.maternClusterKernel d R`: the Matérn cluster kernel.

## Main results

* `TauCeti.Probability.lintegral_thomasKernel`, `TauCeti.Probability.lintegral_maternClusterKernel`:
  the kernels have total mass `1` for `σ ≠ 0`, respectively `R > 0`.
* `TauCeti.Probability.thomasKernel_eq_heatKernel`: the Thomas kernel is the heat kernel at time
  `σ² / 2`.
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

/-- The Thomas kernel is the heat kernel `(4πt)^(-d/2) exp(-‖x‖²/(4t))` at time `t = σ² / 2`. -/
theorem thomasKernel_eq_heatKernel (d : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    thomasKernel d σ x = ENNReal.ofReal (heatKernel (σ ^ 2 / 2) x) := by
  rw [thomasKernel_def, heatKernel_apply, finrank_euclideanSpace_fin]
  ring_nf

/-- The Thomas kernel is measurable. -/
@[fun_prop]
theorem measurable_thomasKernel (d : ℕ) (σ : ℝ) : Measurable (thomasKernel d σ) := by
  simp only [funext (thomasKernel_def d σ)]
  fun_prop

/-- **The Thomas kernel is a probability density**: its total mass is `1` for `σ ≠ 0`. -/
theorem lintegral_thomasKernel {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) : ∫⁻ z, thomasKernel d σ z = 1 := by
  have ht : 0 < σ ^ 2 / 2 := by positivity
  simp_rw [thomasKernel_eq_heatKernel]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel ht)
    (ae_of_all _ fun z ↦ (heatKernel_pos ht z).le), integral_heatKernel ht, ENNReal.ofReal_one]

/-- The **Matérn cluster kernel**, the uniform density on the ball of radius `R` in `ℝᵈ`. -/
noncomputable def maternClusterKernel (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator 1 x

/-- The Matérn cluster kernel is the normalized indicator of the ball. -/
theorem maternClusterKernel_def (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    maternClusterKernel d R x = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator 1 x :=
  (rfl)

/-- The Matérn cluster kernel is measurable. -/
@[fun_prop]
theorem measurable_maternClusterKernel (d : ℕ) (R : ℝ) : Measurable (maternClusterKernel d R) := by
  simp only [funext (maternClusterKernel_def d R)]
  exact (measurable_one.indicator measurableSet_ball).const_mul _

/-- **The Matérn cluster kernel is a probability density**: its total mass is `1` for `R > 0`. -/
theorem lintegral_maternClusterKernel {d : ℕ} {R : ℝ} (hR : 0 < R) :
    ∫⁻ z, maternClusterKernel d R z = 1 := by
  simp_rw [maternClusterKernel_def]
  rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_ball),
    lintegral_indicator_one measurableSet_ball,
    ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne]

/-- **Convolution of Thomas kernels**: `∫ k(x - z) k(y - z) dz` is the density of
`N(0, 2σ² I_d)` at `x - y`, `(4πσ²)^(-d/2) exp(-‖x - y‖²/(4σ²))`. For `σ = 0` both sides are
`0` if `d ≥ 1` and `1` if `d = 0`. -/
theorem lintegral_thomasKernel_mul {d : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z, thomasKernel d σ (x - z) * thomasKernel d σ (y - z) =
      ENNReal.ofReal ((4 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * exp (-‖x - y‖ ^ 2 / (4 * σ ^ 2))) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  -- For `σ = 0` the kernel is the constant `0 ^ (-d / 2)`.
  · rcases eq_or_ne d 0 with rfl | hd
    · simp [thomasKernel_def, volume_euclideanSpace_eq_dirac]
    · have h0 : -(d : ℝ) / 2 ≠ 0 := by simpa using hd
      simp [thomasKernel_def, zero_rpow h0]
  have ht : 0 < σ ^ 2 / 2 := by positivity
  -- The convolution of the heat kernel at time `σ² / 2` with itself is the one at time `σ²`.
  have hconv : ∫ z, heatKernel (σ ^ 2 / 2) z * heatKernel (σ ^ 2 / 2) (x - y - z) =
      heatKernel (σ ^ 2) (x - y) := by
    simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, add_halves] using
      congrFun (heatKernel_convolution_heatKernel ht ht) (x - y)
  have hint : Integrable fun z ↦ heatKernel (σ ^ 2 / 2) z * heatKernel (σ ^ 2 / 2) (x - y - z) :=
    .of_integral_ne_zero (hconv.trans_ne (heatKernel_pos (by positivity) _).ne')
  -- After the translation `z ↦ y + z` and evenness, the integrand is that of the convolution.
  have hpt (z : EuclideanSpace ℝ (Fin d)) :
      thomasKernel d σ (x - (y + z)) * thomasKernel d σ (y - (y + z)) =
        ENNReal.ofReal (heatKernel (σ ^ 2 / 2) z * heatKernel (σ ^ 2 / 2) (x - y - z)) := by
    rw [thomasKernel_eq_heatKernel, thomasKernel_eq_heatKernel, sub_add_cancel_left,
      heatKernel_neg, ← sub_sub, mul_comm, ENNReal.ofReal_mul (heatKernel_pos ht z).le]
  rw [← lintegral_add_left_eq_self _ y]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z ↦ (mul_pos (heatKernel_pos ht _) (heatKernel_pos ht _)).le), hconv,
    heatKernel_apply, finrank_euclideanSpace_fin]

/-- **Convolution of Matérn cluster kernels**: `∫ k(x - z) k(y - z) dz` is the volume of the lens
`B(x, R) ∩ B(y, R)` divided by `|B(0, R)|²`. -/
theorem lintegral_maternClusterKernel_mul {d : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z, maternClusterKernel d R (x - z) * maternClusterKernel d R (y - z) =
      volume (Metric.ball x R ∩ Metric.ball y R) /
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ^ 2 := by
  have hball (w z : EuclideanSpace ℝ (Fin d)) :
      (Metric.ball 0 R).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (w - z) =
        (Metric.ball w R).indicator 1 z :=
    Set.indicator_eq_indicator (by rw [mem_ball_zero_iff, mem_ball_iff_norm']) rfl
  -- The product of the two indicators is the indicator of the lens.
  have hpt (z : EuclideanSpace ℝ (Fin d)) :
      maternClusterKernel d R (x - z) * maternClusterKernel d R (y - z) =
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
            (Metric.ball x R ∩ Metric.ball y R).indicator 1 z := by
    rw [maternClusterKernel_def, maternClusterKernel_def, hball, hball, mul_mul_mul_comm,
      Set.inter_indicator_one, Pi.mul_apply]
  simp_rw [hpt]
  rw [lintegral_const_mul _
      (measurable_one.indicator (measurableSet_ball.inter measurableSet_ball)),
    lintegral_indicator_one (measurableSet_ball.inter measurableSet_ball), ← sq,
    ← ENNReal.inv_pow, mul_comm, div_eq_mul_inv]

end TauCeti.Probability
