/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conditional entropy from atomwise convergence

Almost-everywhere convergence of conditional atom probabilities gives convergence of their
integrated entropy terms. For a countable label of finite entropy the unconditional atom
entropies provide a summable upper bound, so the conditional entropies converge as well.
-/

public section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}

/-- Almost-everywhere convergence of an atom's conditional probabilities implies convergence of
its integrated entropy term, since the entropy integrands are bounded by one. -/
theorem tendsto_integral_negMulLog_condAtomProb [IsFiniteMeasure μ]
    {m : ℕ → MeasurableSpace X} {mLim : MeasurableSpace X} {a : X → ι} {i : ι}
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ condAtomProb μ (m n) a i x) atTop
      (𝓝 (condAtomProb μ mLim a i x))) :
    Tendsto (fun n ↦ ∫ x, negMulLog (condAtomProb μ (m n) a i x) ∂μ) atTop
      (𝓝 (∫ x, negMulLog (condAtomProb μ mLim a i x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
    (integrable_const 1) (fun n ↦ ?_) ?_
  · exact (integrable_negMulLog_condAtomProb (m := m n) a i).aestronglyMeasurable
  · exact norm_negMulLog_condAtomProb_le_one a i
  · filter_upwards [h] with x hx
    exact (continuous_negMulLog.tendsto _).comp hx

/-- Conditional entropy of a countable label of finite entropy converges whenever each
conditional atom probability converges almost everywhere. -/
theorem tendsto_condExpCountablePartitionEntropy_of_tendsto_condAtomProb
    [IsProbabilityMeasure μ] [Countable ι] {m : ℕ → MeasurableSpace X}
    {mLim : MeasurableSpace X} {a : X → ι} (ha : countablePartitionEntropy μ a ≠ ∞)
    (h : ∀ i, ∀ᵐ x ∂μ, Tendsto (fun n ↦ condAtomProb μ (m n) a i x) atTop
      (𝓝 (condAtomProb μ mLim a i x))) :
    Tendsto (fun n ↦ condExpCountablePartitionEntropy μ (m n) a) atTop
      (𝓝 (condExpCountablePartitionEntropy μ mLim a)) := by
  set f : ℕ → ι → ℝ := fun n i ↦ ∫ x, negMulLog (condAtomProb μ (m n) a i x) ∂μ
  set g : ι → ℝ := fun i ↦ ∫ x, negMulLog (condAtomProb μ mLim a i x) ∂μ
  set B : ι → ℝ := fun i ↦ negMulLog (μ.real (a ⁻¹' {i}))
  have hB_nn : ∀ i, 0 ≤ B i := fun i ↦ negMulLog_nonneg measureReal_nonneg measureReal_le_one
  have hB_sum : Summable B := by
    rw [countablePartitionEntropy_def] at ha
    exact (ENNReal.summable_toReal ha).congr fun i ↦ ENNReal.toReal_ofReal (hB_nn i)
  have hf_nn : ∀ n i, 0 ≤ f n i := fun n i ↦ integral_negMulLog_condAtomProb_nonneg _ a i
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ integral_negMulLog_condAtomProb_nonneg _ a i
  have hf_le : ∀ n i, f n i ≤ B i := fun n i ↦ integral_negMulLog_condAtomProb_le a i
  have hg_le : ∀ i, g i ≤ B i := fun i ↦ integral_negMulLog_condAtomProb_le a i
  have hsum : Tendsto (fun n ↦ ∑' i, f n i) atTop (𝓝 (∑' i, g i)) :=
    tendsto_tsum_of_dominated_convergence hB_sum
      (fun i ↦ tendsto_integral_negMulLog_condAtomProb (h i))
      (.of_forall fun n i ↦ by rw [Real.norm_of_nonneg (hf_nn n i)]; exact hf_le n i)
  have hfeq : ∀ n, condExpCountablePartitionEntropy μ (m n) a = ENNReal.ofReal (∑' i, f n i) :=
    fun n ↦ by
      rw [condExpCountablePartitionEntropy_eq_tsum, ENNReal.ofReal_tsum_of_nonneg (hf_nn n)
        (hB_sum.of_nonneg_of_le (hf_nn n) (hf_le n))]
  have hgeq : condExpCountablePartitionEntropy μ mLim a = ENNReal.ofReal (∑' i, g i) := by
    rw [condExpCountablePartitionEntropy_eq_tsum, ENNReal.ofReal_tsum_of_nonneg hg_nn
      (hB_sum.of_nonneg_of_le hg_nn hg_le)]
  simp_rw [hfeq, hgeq]
  exact ENNReal.tendsto_ofReal hsum

end TauCeti
