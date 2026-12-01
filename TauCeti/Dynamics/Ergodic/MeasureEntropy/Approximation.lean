/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.InformationTheory.PartitionEntropy.Mismatch

/-!
# Approximating finite-label entropy rates

A uniform entropy-rate bound passes to a finite label approximated by labels with vanishing
probability of disagreement, since the entropy of the disagreement label tends to zero.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

/-- If finite measurable labels approximate a finite label in measure, a uniform bound on their
entropy rates also bounds the rate of the label being approximated. -/
theorem partitionEntropyRate_le_of_tendsto_measure_ne {X κ : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {a : X → κ} {b : ℕ → X → κ} (ha : Measurable a) (hb : ∀ n, Measurable (b n))
    (hsmall : Tendsto (fun n ↦ μ {x | a x ≠ b n x}) atTop (𝓝 0)) {c : ℝ≥0∞}
    (hc : ∀ n, partitionEntropyRate μ T (b n) ≤ c) : partitionEntropyRate μ T a ≤ c := by
  classical
  have hreal : Tendsto (fun n ↦ μ.real {x | a x ≠ b n x}) atTop (𝓝 0) := by
    simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsmall
  have hl := (tendsto_const_nhds (x := c)).add
    (tendsto_countablePartitionEntropy_mismatchLabel ha hb hreal)
  rw [add_zero] at hl
  exact ge_of_tendsto' hl fun n ↦
    (partitionEntropyRate_le_add_conditionalPartitionEntropy hT ha (hb n)).trans
      (add_le_add (hc n)
        (conditionalPartitionEntropy_le_countablePartitionEntropy_mismatchLabel ha (hb n)))

/-- A reciprocal-natural error bound gives the vanishing disagreement required for
`partitionEntropyRate_le_of_tendsto_measure_ne`. -/
theorem partitionEntropyRate_le_of_measure_ne_le_inv_nat {X κ : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {a : X → κ} {b : ℕ → X → κ} (ha : Measurable a) (hb : ∀ n, Measurable (b n))
    {C : ℕ} (happrox : ∀ n : ℕ, μ {x | a x ≠ b n x} ≤ C * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
    {c : ℝ≥0∞} (hc : ∀ n, partitionEntropyRate μ T (b n) ≤ c) : partitionEntropyRate μ T a ≤ c := by
  apply partitionEntropyRate_le_of_tendsto_measure_ne hT ha hb _ hc
  have hbound : Tendsto (fun n : ℕ ↦ (C : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (Or.inr (ENNReal.natCast_ne_top _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ zero_le) happrox

end TauCeti
