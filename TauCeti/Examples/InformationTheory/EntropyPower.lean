/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DifferentialEntropy.EntropyPower
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate

/-!
# Worked examples: the entropy power inequality

These examples check the normalization of `TauCeti.entropyPower` and the hypotheses of the entropy
power inequality `TauCeti.entropyPower_add_le`.

* Gaussian laws with proportional covariance matrices attain equality.
* For the Gaussian laws in the plane with covariance matrices `diag(1, 2)` and `diag(2, 1)` the
  inequality is strict: the entropy powers are `√2` each, and that of the convolution is `3`.
* The uniform law on the unit cube `[0, 1]^d` has differential entropy `0` and entropy power
  `1 / (2πe)`; by the inequality, the sum of two independent uniform vectors on the cube has
  entropy power at least `2 / (2πe)`.
* In dimension `0` the inequality fails for every pair of measures, so the assumption that the
  dimension is positive cannot be dropped.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace TauCeti.EntropyPowerExamples

/-- Gaussian laws with proportional covariance matrices attain equality in the entropy power
inequality. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (m n : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {c : ℝ} (hc : 0 < c) :
    entropyPower (multivariateGaussian m S ∗ multivariateGaussian n (c • S)) =
      entropyPower (multivariateGaussian m S) + entropyPower (multivariateGaussian n (c • S)) := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hdet (a : ℝ) (ha : 0 < a) :
      (a • S).det ^ (1 / Fintype.card ι : ℝ) = a * S.det ^ (1 / Fintype.card ι : ℝ) := by
    rw [Matrix.det_smul, Real.mul_rpow (by positivity) hS.det_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul ha.le, mul_one_div_cancel hd, Real.rpow_one]
  have hsum : S + c • S = (1 + c) • S := by rw [add_smul, one_smul]
  have hS0 : 0 ≤ S.det ^ (1 / Fintype.card ι : ℝ) := Real.rpow_nonneg hS.det_pos.le _
  rw [Probability.multivariateGaussian_conv_multivariateGaussian _ _ hS.posSemidef
      (hS.smul hc).posSemidef, hsum, entropyPower_multivariateGaussian _ hS,
    entropyPower_multivariateGaussian _ (hS.smul hc),
    entropyPower_multivariateGaussian _ (hS.smul (by positivity : 0 < 1 + c)), hdet c hc,
    hdet (1 + c) (by positivity), ← ENNReal.ofReal_add hS0 (by positivity)]
  congr 1
  ring

/-- The entropy power inequality is strict for the Gaussian laws in the plane with covariance
matrices `diag(1, 2)` and `diag(2, 1)`: it reads `√2 + √2 < 3`. -/
example :
    entropyPower (multivariateGaussian 0 (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ)) +
        entropyPower (multivariateGaussian 0 (Matrix.diagonal ![2, 1])) <
      entropyPower (multivariateGaussian 0 (Matrix.diagonal ![1, 2]) ∗
        multivariateGaussian 0 (Matrix.diagonal ![2, 1])) := by
  have h₁ : (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    Matrix.PosDef.diagonal (by simp [Fin.forall_fin_two])
  have h₂ : (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    Matrix.PosDef.diagonal (by simp [Fin.forall_fin_two])
  have hdet : (Matrix.diagonal ![1, 2] + Matrix.diagonal ![2, 1] :
      Matrix (Fin 2) (Fin 2) ℝ).det = 3 ^ 2 := by
    norm_num [Matrix.det_fin_two]
  have h2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  rw [Probability.multivariateGaussian_conv_multivariateGaussian _ _ h₁.posSemidef h₂.posSemidef,
    entropyPower_multivariateGaussian _ h₁, entropyPower_multivariateGaussian _ h₂,
    entropyPower_multivariateGaussian _ (h₁.add h₂), hdet]
  simp only [Matrix.det_diagonal, Fin.prod_univ_two, Fintype.card_fin, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, mul_one, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_sq (by norm_num), ← ENNReal.ofReal_add h2 h2,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The uniform law on the unit cube `[0, 1]^d`, written as the preimage of the order interval
`Icc 0 1` of `ι → ℝ`, has differential entropy `0`. -/
example {ι : Type*} [Fintype ι] :
    differentialEntropy (volume[|(WithLp.ofLp ⁻¹' Icc 0 1 : Set (EuclideanSpace ℝ ι))]) = 0 := by
  rw [differentialEntropy_cond, measureReal_def,
    (PiLp.volume_preserving_ofLp ι).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

/-- The uniform law on the unit cube `[0, 1]^d` has entropy power `1 / (2πe)`. -/
example {ι : Type*} [Fintype ι] :
    entropyPower (volume[|(WithLp.ofLp ⁻¹' Icc 0 1 : Set (EuclideanSpace ℝ ι))]) =
      ENNReal.ofReal (1 / (2 * Real.pi * Real.exp 1)) := by
  have hQ : volume (WithLp.ofLp ⁻¹' Icc 0 1 : Set (EuclideanSpace ℝ ι)) = 1 := by
    rw [(PiLp.volume_preserving_ofLp ι).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi]
    simp
  rw [entropyPower_cond (by simp [hQ]) (by simp [hQ]), measureReal_def, hQ]
  simp

/-- In positive dimension the sum of two independent uniform vectors on the unit cube has entropy
power at least `2 / (2πe)`, twice that of each summand: this is the entropy power inequality
applied to the uniform law on the cube. -/
example {ι : Type*} [Fintype ι] [Nonempty ι] :
    ENNReal.ofReal (2 / (2 * Real.pi * Real.exp 1)) ≤
      entropyPower (volume[|(WithLp.ofLp ⁻¹' Icc 0 1 : Set (EuclideanSpace ℝ ι))] ∗
        volume[|(WithLp.ofLp ⁻¹' Icc 0 1 : Set (EuclideanSpace ℝ ι))]) := by
  set Q : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' Icc 0 1
  have hQm : MeasurableSet Q := measurableSet_Icc.preimage (WithLp.measurable_ofLp 2 _)
  have hQ : volume Q = 1 := by
    rw [(PiLp.volume_preserving_ofLp ι).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi]
    simp
  have : IsProbabilityMeasure (volume[|Q]) :=
    cond_isProbabilityMeasure_of_finite (by simp [hQ]) (by simp [hQ])
  -- The uniform law on the cube is supported in the ball of radius `√d`.
  have hU : MemLp id 2 (volume[|Q]) := by
    refine MemLp.of_bound aestronglyMeasurable_id √(Fintype.card ι) ?_
    filter_upwards [ae_cond_mem hQm] with x hx
    rw [id, EuclideanSpace.norm_eq]
    gcongr
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _ : ι, (1 : ℝ) := by
          gcongr with i
          rw [Real.norm_of_nonneg (hx.1 i)]
          exact pow_le_one₀ (hx.1 i) (hx.2 i)
      _ = Fintype.card ι := by simp
  have hN : entropyPower (volume[|Q]) = ENNReal.ofReal (1 / (2 * Real.pi * Real.exp 1)) := by
    rw [entropyPower_cond (by simp [hQ]) (by simp [hQ]), measureReal_def, hQ]
    simp
  have h := entropyPower_add_le hU hU
  rwa [hN, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, one_add_one_eq_two]
    at h

/-- In dimension `0` the entropy power inequality fails for every pair of measures: every entropy
power is the positive real number `1 / (2πe)`. -/
example {ι : Type*} [Fintype ι] [IsEmpty ι] (μ ν : Measure (EuclideanSpace ℝ ι)) :
    entropyPower (μ ∗ ν) < entropyPower μ + entropyPower ν := by
  have h (ρ : Measure (EuclideanSpace ℝ ι)) :
      entropyPower ρ = (ENNReal.ofReal (2 * Real.pi * Real.exp 1))⁻¹ := by
    simp [entropyPower_def]
  rw [h, h, h]
  refine ENNReal.lt_add_right (ENNReal.inv_ne_top.2 ?_)
    (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

end TauCeti.EntropyPowerExamples
