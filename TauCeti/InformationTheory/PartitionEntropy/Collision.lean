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
No finiteness of the entropy or of the alphabet is assumed.

## Main results

* `TauCeti.atomInformation_tsum_sq_le_countablePartitionEntropy`: the bound for a probability
  measure, with the collision entropy in `[0, ∞]`.
* `TauCeti.ofReal_neg_log_tsum_sq_le_countablePartitionEntropy`: the bound with the real logarithm
  `-log ∑ᵢ pᵢ²` of the real atom masses, for a probability (or zero) measure.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Lemma 2.10.1 (two independent samples agree with probability at least `2^(-H)`).
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  proof of Proposition 14.6, p. 473 (the same bound by Jensen's inequality).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The collision entropy of a countable measurable label is at most its Shannon entropy. -/
theorem atomInformation_tsum_sq_le_countablePartitionEntropy
    [IsProbabilityMeasure μ] {a : X → ι} (ha : Measurable a) :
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
theorem ofReal_neg_log_tsum_sq_le_countablePartitionEntropy
    [IsZeroOrProbabilityMeasure μ] {a : X → ι} (ha : Measurable a) :
    ENNReal.ofReal (-Real.log (∑' i, μ.real (a ⁻¹' {i}) ^ 2)) ≤ countablePartitionEntropy μ a := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp
  refine le_trans ?_ (atomInformation_tsum_sq_le_countablePartitionEntropy ha)
  have hsum : ∑' i, μ.real (a ⁻¹' {i}) ^ 2 = (∑' i, μ (a ⁻¹' {i}) ^ 2).toReal := by
    rw [ENNReal.tsum_toReal_eq fun i ↦ ENNReal.pow_ne_top (measure_ne_top μ _)]
    simp only [ENNReal.toReal_pow, measureReal_def]
  rw [hsum, atomInformation_def]
  split_ifs
  exacts [le_top, le_rfl]

end TauCeti
