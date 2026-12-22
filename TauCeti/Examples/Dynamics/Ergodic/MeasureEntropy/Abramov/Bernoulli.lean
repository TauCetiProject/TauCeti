/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap
public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Bernoulli
import Mathlib.Probability.ConditionalProbability
import TauCeti.Dynamics.Ergodic.MeasureEntropy.InducedMap
import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Generator
import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Information
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Abramov's formula for induced maps: the one-sided fair shift

For the one-sided fair shift, which is ergodic and not invertible, take the paths starting with
`false`, a set of measure `1 / 2`.

* The return time is geometric: under the normalized restriction it is `k` with probability
  `2⁻¹ ^ k`, for `k ≥ 1`
  (`TauCeti.Examples.AbramovBernoulli.normalized_positiveReturnTime_eq`).
* Abramov's formula gives the induced map entropy `(log 2) / (1 / 2) = 2 log 2`
  (`TauCeti.Examples.AbramovBernoulli.measureEntropy_inducedMap_startFalse`), which is the entropy
  `∑ k, 2⁻¹ ^ k * (k log 2)` of that geometric law.
-/

public section

open MeasureTheory Real Set TauCeti TauCeti.Probability TauCeti.MeasureEntropyExamples
open scoped ENNReal

namespace TauCeti.Examples.AbramovBernoulli

/-- The one-sided binary paths whose first letter is `false`. -/
def startFalse : Set (ℕ → Bool) :=
  {x | x 0 = false}

/-- Membership in `startFalse` reads the first letter. -/
@[simp]
theorem mem_startFalse {x : ℕ → Bool} : x ∈ startFalse ↔ x 0 = false :=
  Iff.rfl

/-- The set `startFalse` is measurable. -/
theorem measurableSet_startFalse : MeasurableSet startFalse :=
  (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) 0) (measurableSet_singleton false)

/-- Half of the paths start with `false`. -/
theorem fairBernoulli_startFalse : fairBernoulli startFalse = 2⁻¹ := by
  have h := fairBernoulli_iteratedPartitionLabel_preimage_singleton 1 fun _ ↦ false
  rw [iteratedPartitionLabel_shift_coordZero, pow_one] at h
  rw [← h]
  congr 1
  ext x
  simp [funext_iff]

/-- **Check.** Under the normalized restriction of the fair law, the return time to the paths
starting with `false` equals `k` with probability `2⁻¹ ^ k`, for `k ≥ 1`. -/
theorem normalized_positiveReturnTime_eq {k : ℕ} (hk : 0 < k) :
    ((fairBernoulli startFalse)⁻¹ • fairBernoulli.restrict startFalse)
      {x | positiveReturnTime (shift Bool) startFalse x = k} = 2⁻¹ ^ k := by
  -- The event is the cylinder of the word `false, true, …, true, false` of length `k + 1`.
  have h := fairBernoulli_iteratedPartitionLabel_preimage_singleton (k + 1)
    fun i ↦ !(decide (i = 0) || decide (i = k))
  have hset : {x | positiveReturnTime (shift Bool) startFalse x = k} ∩ startFalse =
      iteratedPartitionLabel (shift Bool) coordZero (k + 1) ⁻¹'
        {iteratedPartitionLabel (shift Bool) coordZero (k + 1)
          fun i ↦ !(decide (i = 0) || decide (i = k))} := by
    ext x
    simp only [iteratedPartitionLabel_shift_coordZero, mem_inter_iff, mem_ofPred_eq,
      positiveReturnTime_eq_coe_iff hk, mem_startFalse, mem_preimage, mem_singleton_iff,
      funext_iff, shift_iterate_apply, zero_add]
    constructor
    · rintro ⟨⟨hxk, hx⟩, hx0⟩ i
      rcases eq_or_ne i.val 0 with hi | hi
      · simp [hi, hx0]
      rcases eq_or_ne i.val k with hi' | hi'
      · simp [hi', hxk]
      · simpa [hi, hi'] using hx i (Nat.pos_of_ne_zero hi) (by omega)
    · intro hx
      refine ⟨⟨by simpa using hx ⟨k, by omega⟩, fun i hi hik ↦ ?_⟩, by simpa using hx 0⟩
      simpa [hi.ne', hik.ne] using hx ⟨i, by omega⟩
  rw [← ProbabilityTheory.cond, ProbabilityTheory.cond_apply measurableSet_startFalse, inter_comm,
    hset, h, fairBernoulli_startFalse, inv_inv, pow_succ', ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **Check.** The map induced by the one-sided fair shift on the paths starting with `false` has
entropy `2 log 2`. -/
theorem measureEntropy_inducedMap_startFalse :
    measureEntropy ((fairBernoulli startFalse)⁻¹ • fairBernoulli.restrict startFalse)
      (inducedMap (shift Bool) startFalse) = ENNReal.ofReal (2 * log 2) := by
  have hT : Ergodic (shift Bool) fairBernoulli := Measure.ergodic_shift_infinitePi_const fairBit
  rw [hT.measureEntropy_inducedMap measurableSet_startFalse
      (by rw [fairBernoulli_startFalse]; simp),
    measureEntropy_fairBernoulli, fairBernoulli_startFalse, ENNReal.div_eq_inv_mul, inv_inv,
    ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]

end TauCeti.Examples.AbramovBernoulli
