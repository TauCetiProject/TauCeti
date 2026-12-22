/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.KSystem.Pinsker
public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Rotation
public import TauCeti.Probability.Ergodic.Bernoulli.KSystem
import TauCeti.Probability.Ergodic.Bernoulli.TwoSided

/-!
# Worked examples: K-systems and the Pinsker σ-algebra

* An irrational rotation of the circle is ergodic but is not a K-system: its Pinsker σ-algebra is
  the whole σ-algebra. So ergodicity does not characterize K-systems.
* The Pinsker σ-algebra of a two-sided Bernoulli shift is trivial.
-/

public section

open MeasureTheory SymbolicDynamics.FullShift

namespace TauCeti.MeasureEntropyExamples

/-- **Check.** No rotation of the circle is a K-system, although the irrational ones are
ergodic (`TauCeti.MeasureEntropyExamples.ergodic_and_pinsker_eq_rotation`): the arc of length
`1/2` would have positive entropy rate, while the entropy of a rotation is zero. -/
theorem not_isKSystem_rotation (α : ℝ) :
    ¬ IsKSystem (Equiv.addLeft (α : UnitAddCircle)) (volume : Measure UnitAddCircle) := by
  intro h
  have hvol : (volume : Measure UnitAddCircle) (Metric.closedBall 0 (1 / 4)) =
      ENNReal.ofReal (1 / 2) := by
    rw [AddCircle.volume_closedBall]
    norm_num
  refine (h.measureEntropy_pos (measurePreserving_add_left volume (α : UnitAddCircle))
    (measurable_const_add (-(α : UnitAddCircle)))
    (measurableSet_closedBall (x := 0) (ε := 1 / 4)) ?_ ?_).ne'
    (measureEntropy_rotation α)
  · rw [hvol]
    norm_num
  · rw [hvol, Ne, ENNReal.ofReal_eq_one]
    norm_num

/-- **Check.** The Pinsker σ-algebra of a two-sided Bernoulli shift is trivial. -/
theorem pinsker_shift_trivial {A : Type*} [MeasurableSpace A] (p : Measure A)
    [IsProbabilityMeasure p] {s : Set (ℤ → A)}
    (hs : MeasurableSet[pinsker (shiftEquiv (A := A) (1 : ℤ))
      (Measure.infinitePi fun _ : ℤ ↦ p)] s) :
    Measure.infinitePi (fun _ : ℤ ↦ p) s = 0 ∨
      Measure.infinitePi (fun _ : ℤ ↦ p) s = 1 := by
  have hmp : MeasurePreserving (shiftEquiv (A := A) (1 : ℤ)).toEquiv
      (Measure.infinitePi fun _ : ℤ ↦ p) (Measure.infinitePi fun _ : ℤ ↦ p) := by
    have h := (Measure.ergodic_shift_one_infinitePi_const p).toMeasurePreserving
    rwa [← coe_shiftEquiv] at h
  exact (isKSystem_shiftEquiv_one_infinitePi_const p).pinsker_trivial
    hmp (shiftEquiv (A := A) (1 : ℤ)).symm.measurable hs

end TauCeti.MeasureEntropyExamples
