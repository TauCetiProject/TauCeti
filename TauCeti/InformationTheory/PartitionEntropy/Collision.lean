/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
import TauCeti.InformationTheory.ConditionalLabelEntropy.AtomComparison
import TauCeti.MeasureTheory.Integral.Lebesgue.Fiberwise

/-!
# Collision entropy of a countable partition

For two independent observations of a countable label with atom probabilities `pᵢ`, the
probability that the labels agree is `∑' i, pᵢ²`. Its negative logarithm (the collision entropy)
is a lower bound for Shannon entropy, including when the latter is infinite. For a symmetric
random walk this compares entropy at time `n` to the probability of return at time `2n`.

## Main results

* `TauCeti.atomInformation_tsum_sq_le_countablePartitionEntropy`: the bound for a probability
  measure, with the collision entropy valued in `ℝ≥0∞`.
* `TauCeti.ofReal_neg_log_tsum_sq_le_countablePartitionEntropy`: the bound
  `-log ∑ᵢ pᵢ² ≤ H(a)` with the real logarithm, for a probability (or zero) measure.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Lemma 2.10.1 (two independent samples agree with probability at least `2^(-H)`).
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  proof of Proposition 14.6, p. 473.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The collision entropy of a countable measurable label is at most its Shannon entropy. -/
theorem atomInformation_tsum_sq_le_countablePartitionEntropy [IsProbabilityMeasure μ]
    {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {a : X → ι} (ha : Measurable a) :
    atomInformation (∑' i, μ (a ⁻¹' {i}) ^ 2) ≤ countablePartitionEntropy μ a := by
  let p := fun i ↦ μ (a ⁻¹' {i})
  have hp := measurable_of_countable p
  have hmean : (∫⁻ x, p (a x) ∂μ) = ∑' i, μ (a ⁻¹' {i}) ^ 2 := by
    simp only [sq]
    exact Measure.lintegral_comp_eq_tsum_preimage_singleton μ
      (fun i ↦ ha (measurableSet_singleton i)) p
  rw [← hmean, ← lintegral_atomInformation_eq_countablePartitionEntropy ha]
  exact atomInformation_lintegral_le_lintegral_atomInformation (hp.comp ha).aemeasurable

/-- **Shannon entropy dominates collision entropy.** For a probability (or zero) measure and a
measurable countable label `a` with atom masses `pᵢ = μ (a ⁻¹' {i})`, the collision entropy
`-log ∑ᵢ pᵢ²` is at most the Shannon entropy `H(a)`. -/
theorem ofReal_neg_log_tsum_sq_le_countablePartitionEntropy [IsZeroOrProbabilityMeasure μ]
    {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {a : X → ι} (ha : Measurable a) :
    ENNReal.ofReal (-Real.log (∑' i, μ.real (a ⁻¹' {i}) ^ 2)) ≤ countablePartitionEntropy μ a := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp
  have hsum : ∑' i, μ.real (a ⁻¹' {i}) ^ 2 = (∑' i, μ (a ⁻¹' {i}) ^ 2).toReal := by
    rw [ENNReal.tsum_toReal_eq fun i ↦ ENNReal.pow_ne_top (measure_ne_top μ _)]
    simp only [measureReal_def, ENNReal.toReal_pow]
  refine le_trans ?_ (atomInformation_tsum_sq_le_countablePartitionEntropy ha)
  rw [hsum, atomInformation_def]
  split_ifs
  · exact le_top
  · exact le_rfl

end TauCeti
