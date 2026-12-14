/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.InfinitelyDivisible.Basic
import TauCeti.Probability.ConditionalProbability

/-!
# A word of independent letters conditioned on its sum

A word of `n` independent letters of law `μ` on `ℕ` has the product law `wordLaw μ n`. Its sum has
the law `TauCeti.iidSumLaw μ n`, with the real atom `sumMass μ n k` at `k`. The law of the word
given that its sum is `k` is `sumCond μ n k`. This file gives the atoms of `sumCond μ n k`.

## Main definitions

* `TauCeti.Condensation.wordLaw μ n`: the product law of `n` independent letters of law `μ`.
* `TauCeti.Condensation.sumMass μ n k`: the real mass of `{k}` under `TauCeti.iidSumLaw μ n`.
* `TauCeti.Condensation.sumCond μ n k`: the law of the word conditioned on the sum `k`.

## Main statements

* `ProbabilityTheory.cond_pi_real_singleton`: the real mass of a point under a finite product
  measure conditioned on an event `s` is the product of the masses of the coordinates divided by
  the mass of `s` when the point is in `s`, and `0` otherwise.
* `TauCeti.Condensation.sumMass_eq_wordLaw_real`: `sumMass μ n k` is the real mass of the words
  of sum `k`.
* `TauCeti.Condensation.sumCond_singleton`: at a word `w` of sum `k`, the atom of
  `sumCond μ n k` is `(∏ i, μ.real {w i}) / sumMass μ n k`, and it is `0` at the other words.
* `TauCeti.Condensation.isProbabilityMeasure_sumCond` and
  `TauCeti.Condensation.sumCond_eq_zero_iff`: `sumCond μ n k` is a probability measure when
  `0 < sumMass μ n k`, and it is the zero measure exactly when `sumMass μ n k = 0`.

## References

* S. Janson, *Simply generated trees, conditioned Galton-Watson trees, random allocations and
  condensation*, Probability Surveys **9** (2012), pp. 103-252.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory

/-- The real mass of a point `w` under a finite product of σ-finite measures conditioned on an
event `s` is the product of the real masses of the coordinates of `w` divided by the real mass
of `s` when `w ∈ s`, and `0` otherwise. The event `s` need not be measurable. -/
theorem cond_pi_real_singleton {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (s : Set (∀ i, α i)) (w : ∀ i, α i)
    [Decidable (w ∈ s)] :
    (Measure.pi μ)[|s].real {w} =
      if w ∈ s then (∏ i, (μ i).real {w i}) / (Measure.pi μ).real s else 0 := by
  split_ifs with hw
  · rw [cond_real_of_subset (measurableSet_singleton w) (singleton_subset_iff.2 hw)]
    simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  · rw [measureReal_def, cond_apply' (measurableSet_singleton w),
      inter_singleton_eq_empty.2 hw, measure_empty, mul_zero, ENNReal.toReal_zero]

end ProbabilityTheory

namespace TauCeti.Condensation

/-- The law of a word of `n` independent letters of law `μ`. -/
noncomputable abbrev wordLaw (μ : Measure ℕ) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.pi fun _ : Fin n ↦ μ

/-- The real mass of `{k}` under the law of the sum of `n` independent letters of law `μ`. -/
noncomputable def sumMass (μ : Measure ℕ) (n k : ℕ) : ℝ := (TauCeti.iidSumLaw μ n).real {k}

/-- The law of a word of `n` independent letters of law `μ` conditioned on the sum `k`. It is the
zero measure when the event has mass `0`. -/
noncomputable def sumCond (μ : Measure ℕ) (n k : ℕ) : Measure (Fin n → ℕ) :=
  (wordLaw μ n)[|{w : Fin n → ℕ | (∑ i, w i) = k}]

variable {μ : Measure ℕ}

/-- The atom `sumMass μ n k` is the real mass of the words of sum `k`. -/
theorem sumMass_eq_wordLaw_real (n k : ℕ) :
    sumMass μ n k = (wordLaw μ n).real {w | ∑ i, w i = k} := by
  rw [sumMass, iidSumLaw_def, map_measureReal_apply .of_discrete (measurableSet_singleton k),
    preimage_singleton]

/-- The conditional atom formula: at a word `w` of sum `k`, the atom of `sumCond μ n k` is the
product of the atoms of the letters divided by `sumMass μ n k`, and it is `0` at the other
words. This includes the case `sumMass μ n k = 0`, where both sides are `0`. -/
theorem sumCond_singleton [SigmaFinite μ] (n k : ℕ) (w : Fin n → ℕ) :
    (sumCond μ n k).real {w} =
      if (∑ i, w i) = k then (∏ i, μ.real {w i}) / sumMass μ n k else 0 := by
  rw [sumCond, cond_pi_real_singleton, sumMass_eq_wordLaw_real]
  simp only [mem_ofPred_eq]

/-- The conditioned law `sumCond μ n k` is a probability measure when `0 < sumMass μ n k`. -/
theorem isProbabilityMeasure_sumCond {n k : ℕ} (h : 0 < sumMass μ n k) :
    IsProbabilityMeasure (sumCond μ n k) := by
  rw [sumMass_eq_wordLaw_real, measureReal_def, ENNReal.toReal_pos_iff] at h
  exact cond_isProbabilityMeasure_of_finite h.1.ne' h.2.ne

/-- The conditioned law `sumCond μ n k` is the zero measure exactly when `sumMass μ n k = 0`. -/
theorem sumCond_eq_zero_iff {n k : ℕ} : sumCond μ n k = 0 ↔ sumMass μ n k = 0 := by
  rw [sumCond, cond_eq_zero, sumMass_eq_wordLaw_real, measureReal_def, ENNReal.toReal_eq_zero_iff,
    or_comm]

end TauCeti.Condensation
