/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.InformationTheory.PartitionEntropy
public import TauCeti.MeasureTheory.Group.Convolution.Power

/-!
# Entropy of convolution powers

On a countable discrete monoid, write `H(μ) = TauCeti.countablePartitionEntropy μ id`
for the Shannon entropy of a probability measure in natural units. Both bounds also
allow the zero measure, with `H(0) = 0`.

* `MeasureTheory.Measure.countablePartitionEntropy_mconv_le_add` gives
  `H(μ ∗ₘ ν) ≤ H(μ) + H(ν)` for two such measures.
* `MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_add_le` gives
  subadditivity along convolution powers. For a probability measure this says that
  the entropy of the position of a random walk started at the identity is subadditive
  in time, even when the step entropy is infinite.

Both bounds also hold for additive convolution on countable discrete additive monoids.
For walks on groups, this subadditivity underlies the limit formula for Avez entropy.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, §14.1, p. 473,
  the paragraph before (14.3).
* A. Avez, *Entropie des groupes de type fini*, C. R. Acad. Sci. Paris Sér. A 275 (1972),
  1363–1366, cited through Lyons and Peres.
-/

public section

open TauCeti
open scoped MeasureTheory

namespace MeasureTheory.Measure

variable {M : Type*} [Monoid M] [MeasurableSpace M] [Countable M] [MeasurableSingletonClass M]

/-- On a countable discrete monoid, the entropy of a convolution is at most the sum of the
entropies of the two factors when each is a probability measure or the zero measure. -/
@[to_additive
  /-- On a countable discrete additive monoid, the entropy of a convolution is at most the sum
  of the entropies of the two factors when each is a probability measure or the zero measure. -/]
theorem countablePartitionEntropy_mconv_le_add (μ ν : Measure M)
    [IsZeroOrProbabilityMeasure μ] [IsZeroOrProbabilityMeasure ν] :
    countablePartitionEntropy (μ ∗ₘ ν) id ≤
      countablePartitionEntropy μ id + countablePartitionEntropy ν id := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · simp
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure ν
  · simp
  calc
    _ = countablePartitionEntropy (μ.prod ν) (fun p ↦ p.1 * p.2) := by
      rw [mconv, ← countablePartitionEntropy_comp_of_measurePreserving
        (measurable_mul.measurePreserving (μ.prod ν)) measurable_id, Function.id_comp]
    _ ≤ countablePartitionEntropy (μ.prod ν) id := by
      simpa only [Function.comp_id] using
        countablePartitionEntropy_comp_le (μ := μ.prod ν) id (fun p ↦ p.1 * p.2)
    _ = _ := by
      simpa only [id_eq, Prod.id_prod] using
        countablePartitionEntropy_prod (μ := μ) (ν := ν) measurable_id measurable_id

/-- On a countable discrete monoid, the entropies of the convolution powers of a probability
measure or the zero measure are subadditive, including at time zero. -/
@[to_additive countablePartitionEntropy_convolutionPower_add_le
  /-- On a countable discrete additive monoid, the entropies of the convolution powers of a
  probability measure or the zero measure are subadditive, including at time zero. -/]
theorem countablePartitionEntropy_mconvolutionPower_add_le (μ : Measure M)
    [IsZeroOrProbabilityMeasure μ] (m n : ℕ) :
    countablePartitionEntropy (μ.mconvolutionPower (m + n)) id ≤
      countablePartitionEntropy (μ.mconvolutionPower m) id +
        countablePartitionEntropy (μ.mconvolutionPower n) id := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · cases m + n <;> simp
  rw [mconvolutionPower_add]
  exact countablePartitionEntropy_mconv_le_add _ _

end MeasureTheory.Measure
