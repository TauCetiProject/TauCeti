/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ACL.Basic
public import TauCeti.InformationTheory.DifferentialEntropy.EntropyPower
public import TauCeti.InformationTheory.DifferentialEntropy.Triangular
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Examples.InformationTheory.EntropyPower
import TauCeti.Probability.Distributions.Uniform.Affine

/-!
# Worked examples: the entropy of a sum of two uniform variables

Let `X` and `Y` be independent and uniform on the unit interval, so that `X + Y` has the triangular
law on `(0, 2)`. Every entropy in sight is explicit, and these examples compare the values with the
general inequalities for sums of independent variables. All of them are strict here.

* `h(X) = h(Y) = 0` and `h(X + Y) = 1/2`: adding an independent variable increases the entropy
  (`TauCeti.max_differentialEntropy_le_conv`).
* `h((X + Y) / √2) = (1 - log 2) / 2 > 0 = (h(X) + h(Y)) / 2`: Lieb's form of the entropy power
  inequality with weight `1/2` (`TauCeti.le_differentialEntropy_conv_map_sqrt`).
* The entropy powers of `X` and `Y` are `1 / (2πe)` each, and that of `X + Y` is `1 / (2π)`, which
  is larger than their sum `2 / (2πe)` because `2 < e` (`TauCeti.entropyPower_add_le`).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.DifferentialEntropy

/-- The uniform law on the unit interval has differential entropy `0`. -/
theorem differentialEntropy_uniformMeasure_zero_one :
    differentialEntropy (uniformMeasure 0 1) = 0 := by
  simp [uniformMeasure_def]

/-- The sum of two independent uniform variables on the unit interval has differential entropy
`1/2`. -/
theorem differentialEntropy_uniformMeasure_zero_one_conv :
    differentialEntropy (uniformMeasure 0 1 ∗ uniformMeasure 0 1) = ((1 / 2 : ℝ) : EReal) := by
  simpa using differentialEntropy_uniformMeasure_conv_uniformMeasure zero_lt_one
    (rfl : (1 : ℝ) - 0 = 1 - 0)

/-- The sum of two independent uniform variables has strictly larger entropy than each of them. -/
example :
    max (differentialEntropy (uniformMeasure 0 1)) (differentialEntropy (uniformMeasure 0 1)) <
      differentialEntropy (uniformMeasure 0 1 ∗ uniformMeasure 0 1) := by
  rw [max_self, differentialEntropy_uniformMeasure_zero_one,
    differentialEntropy_uniformMeasure_zero_one_conv]
  exact EReal.coe_pos.2 (by norm_num)

/-- For independent uniform variables `X` and `Y` on the unit interval, `√(1/2) X + √(1/2) Y` has
differential entropy `(1 - log 2) / 2`. -/
theorem differentialEntropy_map_sqrt_uniformMeasure_conv :
    differentialEntropy ((uniformMeasure 0 1).map (fun x ↦ √(1 / 2) • x) ∗
      (uniformMeasure 0 1).map (fun x ↦ √(1 / 2) • x)) = (((1 - Real.log 2) / 2 : ℝ) : EReal) := by
  have hs : 0 < √(1 / 2 : ℝ) := by positivity
  have hmap : (uniformMeasure 0 1).map (fun x ↦ √(1 / 2) • x) = uniformMeasure 0 √(1 / 2) := by
    simpa using uniformMeasure_map_affine_pos 0 1 0 hs
  rw [hmap, differentialEntropy_uniformMeasure_conv_uniformMeasure hs rfl, sub_zero,
    Real.log_sqrt (by norm_num), one_div, Real.log_inv]
  congr 1
  ring

/-- Lieb's form of the entropy power inequality with weight `1/2` is strict for two uniform
variables: its right-hand side vanishes, and its left-hand side is `(1 - log 2) / 2 > 0`. -/
example : ((1 / 2 : ℝ) : EReal) * differentialEntropy (uniformMeasure 0 1) +
      ((1 - 1 / 2 : ℝ) : EReal) * differentialEntropy (uniformMeasure 0 1) <
    differentialEntropy ((uniformMeasure 0 1).map (fun x ↦ √(1 / 2) • x) ∗
      (uniformMeasure 0 1).map (fun x ↦ √(1 / 2) • x)) := by
  rw [differentialEntropy_uniformMeasure_zero_one, differentialEntropy_map_sqrt_uniformMeasure_conv,
    mul_zero, mul_zero, add_zero]
  exact EReal.coe_pos.2 (by linarith [Real.log_two_lt_d9])

/-- The isometry from the line to the one-dimensional Euclidean space carries the uniform law on the
unit interval to the uniform law on the unit cube. -/
theorem map_singleton_repr_uniformMeasure_zero_one :
    (uniformMeasure 0 1).map (OrthonormalBasis.singleton (Fin 1) ℝ).repr =
      volume[|coordinateBox (0 : Fin 1 → ℝ) 1] := by
  have he : MeasurePreserving (OrthonormalBasis.singleton (Fin 1) ℝ).repr volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  have hpre : (OrthonormalBasis.singleton (Fin 1) ℝ).repr ⁻¹' coordinateBox (0 : Fin 1 → ℝ) 1 =
      Set.Icc 0 1 := by
    ext x
    simp [mem_coordinateBox]
  ext t ht
  have hvol := he.measure_preimage ((measurableSet_coordinateBox 0 1).inter ht).nullMeasurableSet
  rw [Measure.map_apply he.measurable ht, uniformMeasure_eq_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, cond_apply (measurableSet_coordinateBox 0 1),
    ← hvol, Set.preimage_inter, hpre]
  simp [volume_coordinateBox, Measure.restrict_apply (he.measurable ht), Set.inter_comm]

/-- The sum of two independent uniform variables on the unit interval, seen in the one-dimensional
Euclidean space, has entropy power `1 / (2π)`. -/
theorem entropyPower_cond_coordinateBox_conv :
    entropyPower (volume[|coordinateBox (0 : Fin 1 → ℝ) 1] ∗
      volume[|coordinateBox (0 : Fin 1 → ℝ) 1]) = ENNReal.ofReal (1 / (2 * Real.pi)) := by
  let b := OrthonormalBasis.singleton (Fin 1) ℝ
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := b.repr.toHomeomorph.toMeasurableEquiv
  have he : ⇑e = b.repr := by simp [e]
  -- The isometry carries the sum on the line to the sum in the Euclidean space.
  have hconv := Measure.map_conv_continuousLinearMap (μ := uniformMeasure 0 1)
    (ν := uniformMeasure 0 1) (b.repr.toContinuousLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
  simp only [b, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    map_singleton_repr_uniformMeasure_zero_one] at hconv
  -- It preserves Lebesgue measure, hence the differential entropy.
  have hvol : (volume : Measure ℝ).map e = volume := by
    rw [he]
    exact b.measurePreserving_repr.map_eq
  have hmap := e.internalEnergy_map (U := fun r ↦ r * Real.log r) (m := volume)
    (μ := uniformMeasure 0 1 ∗ uniformMeasure 0 1)
  rw [hvol, he, hconv, ← boltzmannEntropy_def, ← boltzmannEntropy_def] at hmap
  have hh : differentialEntropy (volume[|coordinateBox (0 : Fin 1 → ℝ) 1] ∗
      volume[|coordinateBox (0 : Fin 1 → ℝ) 1]) = ((1 / 2 : ℝ) : EReal) := by
    rw [differentialEntropy_eq_neg_boltzmannEntropy, hmap,
      ← differentialEntropy_eq_neg_boltzmannEntropy,
      differentialEntropy_uniformMeasure_zero_one_conv]
  rw [entropyPower_eq_ofReal hh]
  congr 1
  simp
  field_simp

/-- The entropy power inequality is strict for two uniform variables on the unit interval: it reads
`1 / (2πe) + 1 / (2πe) < 1 / (2π)`. -/
example : entropyPower (volume[|coordinateBox (0 : Fin 1 → ℝ) 1]) +
      entropyPower (volume[|coordinateBox (0 : Fin 1 → ℝ) 1]) <
    entropyPower (volume[|coordinateBox (0 : Fin 1 → ℝ) 1] ∗
      volume[|coordinateBox (0 : Fin 1 → ℝ) 1]) := by
  rw [entropyPower_cond_coordinateBox_conv,
    EntropyPowerExamples.entropyPower_cond_coordinateBox_zero_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity), ← add_div,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.exp_one_gt_d9, Real.pi_pos]

end TauCeti.Examples.DifferentialEntropy
