/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
import TauCeti.InformationTheory.ConditionalLabelEntropy.AtomComparison

/-!
# Collision entropy of a countable partition

For two independent observations of a countable label with atom probabilities `pᵢ`, the
probability that the labels agree is `∑' i, pᵢ²`. Its negative logarithm (the collision entropy)
is a lower bound for Shannon entropy, including when the latter is infinite. For a symmetric
random walk this compares entropy at time `n` to the probability of return at time `2n`.

The comparison follows the entropy bound in R. Lyons and Y. Peres, *Probability on Trees and
Networks*, Cambridge University Press, 2016, proof of Proposition 14.6, p. 473.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Jensen's inequality for information. The information of the mean weight is at most the
mean information, with infinite information allowed at zero weight. -/
theorem atomInformation_lintegral_le_lintegral_atomInformation {q : X → ℝ≥0∞}
    (hq : AEMeasurable q μ) :
    atomInformation (∫⁻ x, q x ∂μ) ≤ ∫⁻ x, atomInformation (q x) ∂μ := by
  set p := ∫⁻ x, q x ∂μ
  rcases le_or_gt p 1 with hp | hp
  · by_cases hfin : (∫⁻ x, atomInformation (q x) ∂μ) = ∞
    · simp [hfin]
    have hr : ∫⁻ x, q x / p ∂μ ≤ 1 := by
      simp only [div_eq_mul_inv, lintegral_mul_const'' _ hq]
      exact ENNReal.div_self_le_one
    simpa using (lintegral_atomInformation_le_and_eq_iff (P := fun _ ↦ p)
      aemeasurable_const hq (.of_forall fun _ ↦ hp) hr hfin).1
  · exact (atomInformation_antitone hp.le).trans (by simp)

/-- The collision entropy of a countable measurable label is at most its Shannon entropy. -/
theorem atomInformation_tsum_sq_le_countablePartitionEntropy
    {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {a : X → ι} (ha : Measurable a) :
    atomInformation (∑' i, μ (a ⁻¹' {i}) ^ 2) ≤ countablePartitionEntropy μ a := by
  let p := fun i ↦ μ (a ⁻¹' {i})
  have hp := measurable_of_countable p
  have hmean : (∫⁻ x, p (a x) ∂μ) = ∑' i, μ (a ⁻¹' {i}) ^ 2 := by
    rw [← lintegral_map hp ha, lintegral_countable']
    simp only [Measure.map_apply ha (measurableSet_singleton _), p, sq]
  rw [← hmean, ← lintegral_atomInformation_eq_countablePartitionEntropy ha]
  exact atomInformation_lintegral_le_lintegral_atomInformation (hp.comp ha).aemeasurable

end TauCeti
