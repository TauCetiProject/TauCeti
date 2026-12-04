/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Bernoulli
public import TauCeti.InformationTheory.ConditionalLabelEntropy
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Shift

/-!
# Checks: information quotients of itineraries

The Shannon–McMillan–Breiman theorem concerns the information quotients
`-log μ(Pⁿ(x)) / n` of the atoms `Pⁿ(x)` of the length-`n` itineraries. Two Checks of these
quotients:

* On the fair Bernoulli shift, the atom of `x` for the coordinate label is the cylinder of the
  first `n` coordinates of `x`, of mass `2⁻¹ ^ n`, so its information is `n log 2` and the
  quotient is `log 2` for `n ≥ 1`, at every point
  (`TauCeti.MeasureEntropyExamples.atomInformation_iteratedPartitionLabel_fairBernoulli`,
  `TauCeti.MeasureEntropyExamples.atomInformation_div_iteratedPartitionLabel_fairBernoulli`).
* Under a Dirac probability, every atom containing the point carrying the mass has measure `1`,
  so the information is `0` there
  (`TauCeti.MeasureEntropyExamples.atomInformation_iteratedPartitionLabel_dirac`); on a singleton
  this holds at every point.
-/

public section

open MeasureTheory Real TauCeti TauCeti.Probability
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

/-- The atom of the length-`n` itinerary of the coordinate label containing `x` is the cylinder of
the first `n` coordinates of `x`; under the fair Bernoulli law it has mass `2⁻¹ ^ n`. -/
theorem fairBernoulli_iteratedPartitionLabel_preimage_singleton (n : ℕ) (x : ℕ → Bool) :
    fairBernoulli (iteratedPartitionLabel (shift Bool) coordZero n ⁻¹'
      {iteratedPartitionLabel (shift Bool) coordZero n x}) = 2⁻¹ ^ n := by
  have hcoord : coordZero = fun x ↦ x 0 := funext coordZero_apply
  rw [hcoord, iteratedPartitionLabel_shift_eval_zero,
    (measurePreserving_block_fairBit Fin.val_injective).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet, Measure.pi_singleton]
  simp

/-- **Check.** On the fair Bernoulli shift the information of the atom of the length-`n`
itinerary of the coordinate label containing any `x` is `n log 2`. -/
theorem atomInformation_iteratedPartitionLabel_fairBernoulli (n : ℕ) (x : ℕ → Bool) :
    atomInformation (fairBernoulli (iteratedPartitionLabel (shift Bool) coordZero n ⁻¹'
      {iteratedPartitionLabel (shift Bool) coordZero n x})) = ENNReal.ofReal (n * log 2) := by
  rw [fairBernoulli_iteratedPartitionLabel_preimage_singleton,
    atomInformation_of_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))]
  simp [log_pow, log_inv]

/-- **Check.** On the fair Bernoulli shift the information quotient `-log μ(Pⁿ(x)) / n` of the
coordinate label is `log 2` at every point, for every `n ≥ 1`. -/
theorem atomInformation_div_iteratedPartitionLabel_fairBernoulli {n : ℕ} (hn : n ≠ 0)
    (x : ℕ → Bool) :
    atomInformation (fairBernoulli (iteratedPartitionLabel (shift Bool) coordZero n ⁻¹'
      {iteratedPartitionLabel (shift Bool) coordZero n x})) / n = ENNReal.ofReal (log 2) := by
  rw [atomInformation_iteratedPartitionLabel_fairBernoulli, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, mul_comm, ENNReal.mul_div_cancel_right (by exact_mod_cast hn)
      (ENNReal.natCast_ne_top n)]

/-- **Check.** Under a Dirac probability `δ_x`, every itinerary atom containing `x` has
measure `1`, so its information is `0`, for every map and label. -/
theorem atomInformation_iteratedPartitionLabel_dirac {X ι : Type*} [MeasurableSpace X]
    (T : X → X) (a : X → ι) (n : ℕ) (x : X) :
    atomInformation ((Measure.dirac x) (iteratedPartitionLabel T a n ⁻¹'
      {iteratedPartitionLabel T a n x})) = 0 := by
  rw [Measure.dirac_apply_of_mem (Set.mem_preimage.2 rfl), atomInformation_one]

end TauCeti.MeasureEntropyExamples
