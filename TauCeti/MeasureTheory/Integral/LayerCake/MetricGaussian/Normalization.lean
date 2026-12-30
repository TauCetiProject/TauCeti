/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module


public import TauCeti.MeasureTheory.Integral.LayerCake.MetricGaussian.Basic
public import TauCeti.Geometry.Euclidean.Volume.UnitBall.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Euclidean.Volume.UnitBall.Gaussian
import TauCeti.Topology.Algebra.Order.Field

/-!
# Gaussian limits with the Euclidean small-ball normalization

For a measure with Euclidean small-ball ratio and a finite global power bound on ball
volumes at the same center, the Gaussian mass divided by the scale to the dimension
tends to `π ^ (n / 2)`. The layer-cake limit in `MetricGaussian.Basic` expresses the limit
as an integral. The lemma `lintegral_exp_neg_mul_unitBallVolume` in
`TauCeti.Geometry.Euclidean.Volume.UnitBall.Gaussian` evaluates this integral. With scale
`√(4τ) b(τ)`, if `b(τ)` is eventually positive and tends to `b₀` as `τ` tends to zero from
above, the normalization `(4πτ) ^ (-n / 2)` gives the limit `b₀ ^ n`.
-/

open Filter Metric Set TauCeti
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-- Under a global power bound, the Euclidean small-ball volume ratio gives the Euclidean
small-scale Gaussian mass after dividing by the radius to the dimension. -/
public theorem tendsto_lintegral_gaussian_dist_div_pow_of_unitBallVolume
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (p : X) (n : ℕ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ r > 0, μ (ball p r) ≤ C * ENNReal.ofReal r ^ n)
    (hball : Tendsto (fun r : ℝ ↦ μ (ball p r) / ENNReal.ofReal r ^ n) (𝓝[>] 0)
      (𝓝 (unitBallVolume n))) :
    Tendsto (fun r : ℝ ↦ (∫⁻ x, ENNReal.ofReal (Real.exp (-((dist x p / r) ^ 2))) ∂μ) /
      ENNReal.ofReal r ^ n) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)))) := by
  simpa only [lintegral_exp_neg_mul_unitBallVolume] using
    μ.tendsto_lintegral_gaussian_dist_div_pow p n hC hbound hball

private theorem gaussianNormalization_mul_radius_pow (n : ℕ) {τ b : ℝ} (hτ : 0 < τ)
    (hb : 0 < b) :
    ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2)) *
        ENNReal.ofReal (Real.sqrt (4 * τ) * b) ^ n =
      ENNReal.ofReal b ^ n / ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)) := by
  have h4τ : 0 < 4 * τ := mul_pos (by norm_num) hτ
  have h4πτ : 0 ≤ 4 * Real.pi * τ := mul_nonneg (by positivity) hτ.le
  have hz : 4 * Real.pi * τ = Real.pi * (4 * τ) := by ring
  have hs := Real.pow_sqrt_eq_rpow h4τ.le n
  rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) hb.le), ← ENNReal.ofReal_pow hb.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h4πτ _),
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos Real.pi_pos _)]
  congr 1
  rw [hz, neg_div, Real.rpow_neg (by positivity), Real.mul_rpow Real.pi_pos.le h4τ.le,
    mul_pow, hs]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2)),
    ne_of_gt (Real.rpow_pos_of_pos h4τ ((n : ℝ) / 2))]

/-- If the radius multiplier is eventually positive and converges, the normalized Gaussian
mass tends to its limit raised to the small-ball dimension, even for a zero limit. -/
public theorem tendsto_rpow_mul_lintegral_gaussian_dist {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X]
    (μ : Measure X) [OpensMeasurableSpace X] (p : X) (n : ℕ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ r > 0, μ (ball p r) ≤ C * ENNReal.ofReal r ^ n)
    (hball : Tendsto (fun r : ℝ ↦ μ (ball p r) / ENNReal.ofReal r ^ n) (𝓝[>] 0)
      (𝓝 (unitBallVolume n)))
    {b : ℝ → ℝ} {b₀ : ℝ} (hbpos : ∀ᶠ τ in 𝓝[>] 0, 0 < b τ)
    (hb : Tendsto b (𝓝[>] 0) (𝓝 b₀)) :
    Tendsto (fun τ : ℝ ↦ ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2)) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (-((dist x p / (Real.sqrt (4 * τ) * b τ)) ^ 2))) ∂μ)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal b₀ ^ n)) := by
  let r : ℝ → ℝ := fun τ ↦ Real.sqrt (4 * τ) * b τ
  have hr : Tendsto r (𝓝[>] 0) (𝓝[>] 0) :=
    (TauCeti.tendsto_mul_nhdsGT_zero hbpos hb (Real.tendsto_sqrt_nhdsGT_zero.comp
      (TauCeti.tendsto_const_mul_nhdsGT_zero (by norm_num : (0 : ℝ) < 4)))).congr
      fun _ ↦ mul_comm _ _
  have hrpos := hr.eventually self_mem_nhdsWithin
  have hG :=
    (tendsto_lintegral_gaussian_dist_div_pow_of_unitBallVolume μ p n hC hbound hball).comp hr
  let P : ℝ≥0∞ := ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2))
  have hP : P ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos Real.pi_pos _)).ne'
  have hPt : P ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfac : Tendsto (fun τ ↦ ENNReal.ofReal (b τ) ^ n / P) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal b₀ ^ n / P)) := by
    have h := (ENNReal.continuous_pow n |>.tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto b₀).comp hb)
    simpa only [Function.comp_apply, div_eq_mul_inv] using
      ENNReal.Tendsto.mul h (Or.inr (ENNReal.inv_ne_top.mpr hP)) tendsto_const_nhds
        (Or.inr (by finiteness))
  have hlim := ENNReal.Tendsto.mul hfac (Or.inr hPt) hG (Or.inl hP)
  -- Name the Euclidean constant on both sides of the quotient so it cancels.
  change Tendsto _ _ (𝓝 ((ENNReal.ofReal b₀ ^ n / P) * P)) at hlim
  rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hP hPt, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hbpos, hrpos, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with τ hbτ hrτ hτ'
  have hprod : ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2)) * ENNReal.ofReal (r τ) ^ n =
      ENNReal.ofReal (b τ) ^ n / P := gaussianNormalization_mul_radius_pow n hτ' hbτ
  simp only [Function.comp_apply]
  rw [← hprod, mul_assoc, ENNReal.mul_div_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.2 hrτ).ne')
    (by finiteness)]

end MeasureTheory.Measure
