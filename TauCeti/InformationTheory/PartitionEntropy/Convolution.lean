/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.InformationTheory.PartitionEntropy
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.InformationTheory.PartitionEntropy.Mixture
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.RandomWalk

/-!
# Entropy of convolution powers

On a countable discrete monoid, write `H(μ) = TauCeti.countablePartitionEntropy μ id`
for the Shannon entropy of a probability measure in natural units, with `H(0) = 0`.

* `MeasureTheory.Measure.countablePartitionEntropy_mconv_le_add` gives
  `H(μ ∗ₘ ν) ≤ H(μ) + H(ν)` for two such measures, each a probability measure or zero.
* `MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_add_le` gives
  subadditivity along convolution powers of a probability measure or the zero measure.
  For a probability measure this says that the entropy of the position of a random walk
  started at the identity is subadditive in time, even when the step entropy is infinite.
* `MeasureTheory.Measure.countablePartitionEntropy_le_countablePartitionEntropy_mconv_left`
  gives `H(ν) ≤ H(μ ∗ₘ ν)` on a left-cancellative monoid, for a probability measure `μ` and
  a probability measure or zero `ν`: `μ ∗ₘ ν` is the mixture over `g ∼ μ` of the left
  translates of `ν`, each of entropy `H(ν)`, and entropy is concave.
* `MeasureTheory.Measure.monotone_countablePartitionEntropy_mconvolutionPower` deduces that
  the entropies of the convolution powers of a probability measure or the zero measure are
  nondecreasing.
* `MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_uniformOn_univ` computes
  `H(μ^{*n}) = log |G|` for `n ≥ 1` when `μ` is the uniform law on a finite group `G`, which is
  its own convolution power at every positive time.

These bounds also hold for additive convolution on countable discrete additive monoids, and the
uniform-law formula for additive convolution on finite additive groups.
For walks on groups, subadditivity and monotonicity underlie the limit formula for Avez
entropy, the second one taking care of steps of infinite entropy.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, §14.1, p. 473,
  the paragraph before (14.3) (subadditivity and monotonicity).
* A. Avez, *Entropie des groupes de type fini*, C. R. Acad. Sci. Paris Sér. A 275 (1972),
  1363–1366, cited through Lyons and Peres.
-/

public section

open TauCeti ProbabilityTheory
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

/-- On a countable discrete left-cancellative monoid, convolving on the left with a probability
measure does not decrease entropy: `H(ν) ≤ H(μ ∗ₘ ν)` when `ν` is a probability measure or the
zero measure. -/
@[to_additive
  /-- On a countable discrete left-cancellative additive monoid, convolving on the left with a
  probability measure does not decrease entropy: `H(ν) ≤ H(μ ∗ ν)` when `ν` is a probability
  measure or the zero measure. -/]
theorem countablePartitionEntropy_le_countablePartitionEntropy_mconv_left [IsLeftCancelMul M]
    (μ ν : Measure M) [IsProbabilityMeasure μ] [IsZeroOrProbabilityMeasure ν] :
    countablePartitionEntropy ν id ≤ countablePartitionEntropy (μ ∗ₘ ν) id := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure ν
  · simp
  -- `μ ∗ₘ ν` is the mixture over `g ∼ μ` of the left translates `ν.map (g * ·)` of `ν`, which
  -- all have the entropy of `ν` since left multiplication is injective.
  have htr (g : M) :
      countablePartitionEntropy (multiplicativeWalk ν g) id = countablePartitionEntropy ν id := by
    rw [multiplicativeWalk_apply, ← countablePartitionEntropy_comp_of_measurePreserving
      ((measurable_const_mul g).measurePreserving ν) measurable_id]
    exact countablePartitionEntropy_comp_of_injective id (mul_right_injective g)
  calc
    _ = ∫⁻ g, countablePartitionEntropy (multiplicativeWalk ν g) id ∂μ := by
      simp only [htr, lintegral_const, measure_univ, mul_one]
    _ ≤ countablePartitionEntropy (multiplicativeWalk ν ∘ₘ μ) id :=
      lintegral_countablePartitionEntropy_le_countablePartitionEntropy_comp μ _ measurable_id
    _ = _ := by rw [bind_multiplicativeWalk]

/-- On a countable discrete left-cancellative monoid, the entropies of the convolution powers of
a probability measure or the zero measure are nondecreasing, even when they are infinite. -/
@[to_additive monotone_countablePartitionEntropy_convolutionPower
  /-- On a countable discrete left-cancellative additive monoid, the entropies of the
  convolution powers of a probability measure or the zero measure are nondecreasing, even when
  they are infinite. -/]
theorem monotone_countablePartitionEntropy_mconvolutionPower [IsLeftCancelMul M] (μ : Measure M)
    [IsZeroOrProbabilityMeasure μ] :
    Monotone fun n ↦ countablePartitionEntropy (μ.mconvolutionPower n) id := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · refine monotone_nat_of_le_succ fun n ↦ ?_
    cases n <;> simp
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [mconvolutionPower_succ']
  exact countablePartitionEntropy_le_countablePartitionEntropy_mconv_left _ _

/-- On a finite group, the walk with uniform steps has the uniform law at every positive time, so
its entropy at time `n ≥ 1` is `log |G|`. -/
@[to_additive countablePartitionEntropy_convolutionPower_uniformOn_univ
  /-- On a finite additive group, the walk with uniform steps has the uniform law at every positive
  time, so its entropy at time `n ≥ 1` is `log |G|`. -/]
theorem countablePartitionEntropy_mconvolutionPower_uniformOn_univ {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype G] {n : ℕ} (hn : n ≠ 0) :
    countablePartitionEntropy ((uniformOn (Set.univ : Set G)).mconvolutionPower n) id =
      ENNReal.ofReal (Real.log (Fintype.card G)) := by
  rw [mconvolutionPower_eq_self_of_isMulLeftInvariant _ hn,
    countablePartitionEntropy_uniformOn_univ_id]

end MeasureTheory.Measure
