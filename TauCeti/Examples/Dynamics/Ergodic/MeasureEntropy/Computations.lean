/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Bernoulli
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Markov
public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Basic

/-!
# Worked examples: entropy of Bernoulli and Markov shifts

Checks for the entropy formulas `TauCeti.measureEntropy_bernoulliShift`,
`TauCeti.measureEntropy_bernoulliShift_twoSided` and `TauCeti.measureEntropy_markovShift`.

* The uniform Bernoulli shift on three symbols has entropy `log 3`, one-sided and two-sided
  (`measureEntropy_uniformThree`, `measureEntropy_uniformThree_twoSided`).
* The Bernoulli shift whose alphabet law is a point mass has entropy `0`
  (`measureEntropy_bernoulliShift_dirac`).
* The symmetric two-state chain, which flips with probability `p`, preserves the uniform law on
  `Bool`, and its stationary Markov shift has entropy `-(p log p + (1 - p) log (1 - p))`
  (`measureEntropy_symmetricTwoStateChain`).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

/-- The uniform law on three symbols. -/
noncomputable abbrev uniformThree : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count

instance instIsProbabilityMeasureUniformThree : IsProbabilityMeasure uniformThree :=
  ⟨by
    rw [smul_apply, Measure.count_univ]
    simp [ENNReal.inv_mul_cancel]⟩

/-- Each symbol has mass `1/3` under the uniform law on three symbols. -/
theorem uniformThree_real_singleton (i : Fin 3) : uniformThree.real {i} = 3⁻¹ := by
  simp [Measure.real]

/-- The uniform law on three symbols has entropy `log 3`. -/
theorem countablePartitionEntropy_uniformThree :
    countablePartitionEntropy uniformThree id = ENNReal.ofReal (log 3) := by
  rw [countablePartitionEntropy_def, tsum_fintype]
  simp only [Set.preimage_id, uniformThree_real_singleton, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [negMulLog, log_inv]
  push_cast
  ring

/-- The one-sided uniform Bernoulli shift on three symbols has entropy `log 3`. -/
theorem measureEntropy_uniformThree :
    measureEntropy (Measure.infinitePi fun _ : ℕ ↦ uniformThree) (shift (Fin 3)) =
      ENNReal.ofReal (log 3) := by
  rw [measureEntropy_bernoulliShift, countablePartitionEntropy_uniformThree]

/-- The two-sided uniform Bernoulli shift on three symbols has entropy `log 3`. -/
theorem measureEntropy_uniformThree_twoSided :
    measureEntropy (Measure.infinitePi fun _ : ℤ ↦ uniformThree)
        (SymbolicDynamics.FullShift.shift (1 : ℤ)) =
      ENNReal.ofReal (log 3) := by
  rw [measureEntropy_bernoulliShift_twoSided, countablePartitionEntropy_uniformThree]

/-- The one-sided Bernoulli shift whose alphabet law is a point mass has entropy `0`. -/
theorem measureEntropy_bernoulliShift_dirac {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (a : A) :
    measureEntropy (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac a) (shift A) = 0 := by
  rw [measureEntropy_bernoulliShift, countablePartitionEntropy_dirac]

/-- The symmetric two-state chain preserves the uniform law on `Bool`. -/
theorem invariant_fairBit (p : unitInterval) :
    (twoStateChain p p).Invariant fairBit := by
  refine ((twoStateChain_isReversible_iff p p fairBit).2 ?_).invariant
  simp only [fairBit_real_singleton]

/-- **Two-state Markov shift.** The stationary Markov shift of the chain on `Bool` that flips
with probability `p`, started from the uniform law, has entropy
`-(p log p + (1 - p) log (1 - p))`. -/
theorem measureEntropy_symmetricTwoStateChain (p : unitInterval) :
    measureEntropy (markovChainLaw fairBit (twoStateChain p p)) (shift Bool) =
      ENNReal.ofReal (-(p * log p + (1 - p) * log (1 - p))) := by
  rw [measureEntropy_markovShift (invariant_fairBit p)]
  simp only [Fintype.sum_bool, twoStateChain_false_real_true, twoStateChain_false_real_false,
    twoStateChain_true_real_true, twoStateChain_true_real_false]
  have hhalf (b : Bool) : fairBit {b} = 2⁻¹ := by
    simp
  rw [hhalf, hhalf, ← mul_add, add_comm (ENNReal.ofReal (negMulLog (1 - p))),
    ← ENNReal.ofReal_add (negMulLog_nonneg (unitInterval.nonneg p) (unitInterval.le_one p))
      (negMulLog_nonneg (sub_nonneg.2 (unitInterval.le_one p))
        (sub_le_self _ (unitInterval.nonneg p))),
    ← mul_two, ← mul_assoc, mul_right_comm, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_mul]
  congr 1
  simp only [negMulLog]
  ring

end TauCeti.MeasureEntropyExamples
