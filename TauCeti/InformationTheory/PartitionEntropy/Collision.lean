/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Shannon entropy and the collision probability

Let `a` be a measurable countable label under a probability measure `μ`, with atom masses
`pᵢ = μ (a ⁻¹' {i})`. The *collision probability* `∑ᵢ pᵢ²` is the probability that two
independent samples of `μ` fall in the same atom, and `-log ∑ᵢ pᵢ²` is the collision entropy
(the Rényi entropy of order `2`). It is at most the Shannon entropy
`H(a) = ∑ᵢ -pᵢ log pᵢ` (`TauCeti.countablePartitionEntropy`):
Jensen's inequality for the concave logarithm and the law `p` gives
`∑ᵢ pᵢ log pᵢ ≤ log ∑ᵢ pᵢ²`.

No finiteness of `H(a)` or of the alphabet is assumed.

This is the inequality through which the entropy of the convolution powers of a symmetric random
walk is bounded below by its return probabilities, since for a symmetric step law the collision
probability of the law at time `n` is the return probability at time `2n`.

## Main results

* `TauCeti.ofReal_neg_log_tsum_sq_le_countablePartitionEntropy`: for a probability (or zero)
  measure and a measurable countable label, `-log ∑ᵢ pᵢ² ≤ H(a)`.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Lemma 2.10.1 (two independent samples agree with probability at least `2^(-H)`).
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  proof of Proposition 14.6, p. 473 (the same bound by Jensen's inequality).
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}

/-- For `0 ≤ p` and `0 < s`, `p (-log s) + p - p² / s ≤ -p log p`: the bound `log x ≤ x - 1` at
`x = p / s`, multiplied by `p`. -/
private theorem mul_neg_log_add_sub_le_negMulLog {p s : ℝ} (hp : 0 ≤ p) (hs : 0 < s) :
    p * -log s + p - p ^ 2 / s ≤ negMulLog p := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hs)) hp.le
  have e : p * (p / s - 1) = p ^ 2 / s - p := by
    field_simp
  rw [log_div hp.ne' hs.ne', e] at h
  rw [negMulLog]
  linarith

/-- **Shannon entropy dominates collision entropy.** For a probability (or zero) measure and a
measurable countable label `a` with atom masses `pᵢ = μ (a ⁻¹' {i})`, the collision entropy
`-log ∑ᵢ pᵢ²` is at most the Shannon entropy `H(a)`. -/
theorem ofReal_neg_log_tsum_sq_le_countablePartitionEntropy [IsZeroOrProbabilityMeasure μ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] {a : X → ι}
    (ha : Measurable a) :
    ENNReal.ofReal (-log (∑' i, μ.real (a ⁻¹' {i}) ^ 2)) ≤ countablePartitionEntropy μ a := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp
  have hp0 (i : ι) : 0 ≤ μ.real (a ⁻¹' {i}) := measureReal_nonneg
  have hp1 (i : ι) : μ.real (a ⁻¹' {i}) ≤ 1 := measureReal_le_one
  -- the atom masses sum to `1`
  have hp : HasSum (fun i ↦ μ.real (a ⁻¹' {i})) 1 := by
    have hsum : ∑' i, μ (a ⁻¹' {i}) = 1 := by
      rw [tsum_measure_preimage_singleton_eq_measure_univ ha, measure_univ]
    have h := (ENNReal.summable_toReal (hsum ▸ ENNReal.one_ne_top)).hasSum
    rwa [← ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top μ _, hsum, ENNReal.toReal_one] at h
  have hsq : Summable fun i ↦ μ.real (a ⁻¹' {i}) ^ 2 :=
    hp.summable.of_nonneg_of_le (fun i ↦ sq_nonneg _) fun i ↦ by
      nlinarith [hp0 i, hp1 i]
  set s := ∑' i, μ.real (a ⁻¹' {i}) ^ 2
  rcases (tsum_nonneg fun i ↦ sq_nonneg (μ.real (a ⁻¹' {i})) : 0 ≤ s).eq_or_lt with hs | hs
  · rw [show s = 0 from hs.symm]
    simp
  rcases eq_or_ne (countablePartitionEntropy μ a) ∞ with hH | hH
  · rw [hH]
    exact le_top
  -- with finite entropy, compare the real series termwise
  have hneg0 (i : ι) := negMulLog_nonneg (hp0 i) (hp1 i)
  rw [countablePartitionEntropy_def] at hH ⊢
  have hneg : Summable fun i ↦ negMulLog (μ.real (a ⁻¹' {i})) := by
    simpa only [ENNReal.toReal_ofReal (hneg0 _)] using ENNReal.summable_toReal hH
  rw [← ENNReal.ofReal_tsum_of_nonneg hneg0 hneg]
  refine ENNReal.ofReal_le_ofReal (hasSum_le
    (fun i ↦ mul_neg_log_add_sub_le_negMulLog (hp0 i) hs) ?_ hneg.hasSum)
  convert ((hp.mul_right (-log s)).add hp).sub (hsq.hasSum.div_const s) using 1
  rw [div_self hs.ne']
  ring

end TauCeti
