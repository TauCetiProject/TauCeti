/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Equicontinuous
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Dynamics.Ergodic.AddCircle.Add

/-!
# Worked example: irrational rotations have zero entropy

A rotation `x ↦ ↑α + x` of `UnitAddCircle` by an irrational `α` is ergodic for the Haar
probability, yet it is an isometry, so its measure entropy is `0` and its Pinsker σ-algebra is the
whole σ-algebra. Ergodicity alone therefore does not force a
trivial Pinsker σ-algebra.
-/

public section

open MeasureTheory TauCeti

namespace TauCeti.MeasureEntropyExamples

variable {α : ℝ}

/-- Every rotation of `UnitAddCircle` has measure entropy `0`. -/
theorem measureEntropy_rotation (α : ℝ) :
    measureEntropy (volume : Measure UnitAddCircle) ((α : UnitAddCircle) + ·) = 0 :=
  (isometry_add_left _).lipschitzWith.measureEntropy_eq_zero (measurePreserving_add_left volume _)

/-- **Check.** The Pinsker σ-algebra of an irrational rotation is the whole σ-algebra, although
the rotation is ergodic. -/
theorem ergodic_and_pinsker_eq_rotation (hα : Irrational α) :
    Ergodic ((α : UnitAddCircle) + ·) (volume : Measure UnitAddCircle) ∧
      pinsker ((α : UnitAddCircle) + ·) (volume : Measure UnitAddCircle) =
        (inferInstance : MeasurableSpace UnitAddCircle) :=
  ⟨AddCircle.ergodic_add_left_coe_iff.2 (by rwa [div_one]),
    (isometry_add_left _).lipschitzWith.pinsker_eq (measurePreserving_add_left volume _)⟩

end TauCeti.MeasureEntropyExamples
