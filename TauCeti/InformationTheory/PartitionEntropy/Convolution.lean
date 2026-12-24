/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.InformationTheory.PartitionEntropy
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.InformationTheory.PartitionEntropy.Mixture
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
* `MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_mul_le` iterates it:
  `H(μ^{*(q m)}) ≤ q H(μ^{*m})`.
* `MeasureTheory.Measure.countablePartitionEntropy_le_countablePartitionEntropy_mconv_left`
  gives `H(ν) ≤ H(μ ∗ₘ ν)` on a left-cancellative monoid, for a probability measure `μ` and
  a probability measure or zero `ν`: `μ ∗ₘ ν` is the mixture over `g ∼ μ` of the left
  translates of `ν`, each of entropy `H(ν)`, and entropy is concave.
* `MeasureTheory.Measure.monotone_countablePartitionEntropy_mconvolutionPower` deduces that
  the entropies of the convolution powers of a probability measure or the zero measure are
  nondecreasing. With the previous bound this gives
  `H(μ^{*k}) ≤ (k / m + 1) H(μ^{*m})` for `m ≥ 1`
  (`MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_le_div_add_one_mul`).

These bounds also hold for additive convolution on countable discrete additive monoids.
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
open scoped MeasureTheory ENNReal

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

/-- On a countable discrete monoid, the entropy of the convolution power of order `q m` of a
probability measure or the zero measure is at most `q` times that of order `m`. -/
@[to_additive countablePartitionEntropy_convolutionPower_mul_le
  /-- On a countable discrete additive monoid, the entropy of the convolution power of order
  `q m` of a probability measure or the zero measure is at most `q` times that of order `m`. -/]
theorem countablePartitionEntropy_mconvolutionPower_mul_le (μ : Measure M)
    [IsZeroOrProbabilityMeasure μ] (q m : ℕ) :
    countablePartitionEntropy (μ.mconvolutionPower (q * m)) id ≤
      q * countablePartitionEntropy (μ.mconvolutionPower m) id := by
  induction q with
  | zero => simp [countablePartitionEntropy_dirac]
  | succ q ih =>
    rw [add_mul, one_mul, Nat.cast_succ, add_mul, one_mul]
    exact (countablePartitionEntropy_mconvolutionPower_add_le μ _ _).trans (by gcongr)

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

/-- On a countable discrete left-cancellative monoid, the entropy of every convolution power of a
probability measure or the zero measure is controlled by that of a fixed positive order `m`:
`H(μ^{*k}) ≤ (k / m + 1) H(μ^{*m})`. -/
@[to_additive countablePartitionEntropy_convolutionPower_le_div_add_one_mul
  /-- On a countable discrete left-cancellative additive monoid, the entropy of every convolution
  power of a probability measure or the zero measure is controlled by that of a fixed positive
  order `m`: `H(μ^{*k}) ≤ (k / m + 1) H(μ^{*m})`. -/]
theorem countablePartitionEntropy_mconvolutionPower_le_div_add_one_mul [IsLeftCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) (k : ℕ) :
    countablePartitionEntropy (μ.mconvolutionPower k) id ≤
      ((k : ℝ≥0∞) / m + 1) * countablePartitionEntropy (μ.mconvolutionPower m) id := by
  -- `k ≤ (k / m + 1) m`, and the entropies are nondecreasing and subadditive.
  have hmono := monotone_countablePartitionEntropy_mconvolutionPower μ
    (Nat.lt_div_mul_add (a := k) hm).le
  rw [← Nat.succ_mul] at hmono
  refine hmono.trans <| (countablePartitionEntropy_mconvolutionPower_mul_le μ _ m).trans ?_
  push_cast
  gcongr
  rw [ENNReal.le_div_iff_mul_le (by simp [hm.ne']) (by simp)]
  exact_mod_cast Nat.div_mul_le_self k m

end MeasureTheory.Measure
