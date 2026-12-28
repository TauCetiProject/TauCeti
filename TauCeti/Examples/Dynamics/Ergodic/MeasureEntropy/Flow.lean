/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.LinearTorusFlow
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Dynamics.Flow.InvariantProbabilities.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Equicontinuous
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Flow.Basic

/-!
# Worked example: linear flows on tori have entropy zero

Every time map of a linear flow on a torus is an isometry, so it has entropy `0` for every
invariant probability, not only for the volume. By Abramov's formula it is enough to know this for
the time-one map.
-/

public section

open MeasureTheory TauCeti

namespace TauCeti.MeasureEntropyExamples

variable {ι : Type*} [Finite ι]

/-- **Check.** For a linear flow on a torus, `h_ν(ϕ t) = 0` for every invariant probability `ν` of
the flow and every time `t`. -/
theorem measureEntropy_linearTorusFlow (v : ι → ℝ) {ν : ProbabilityMeasure (UnitAddTorus ι)}
    (hν : ν ∈ Flow.flowInvariantProbabilities (linearTorusFlow v)) (t : ℝ) :
    measureEntropy (ν : Measure (UnitAddTorus ι)) (linearTorusFlow v t) = 0 := by
  have := Fintype.ofFinite ι
  have hiso : LipschitzWith 1 (linearTorusFlow v 1) := by
    simpa only [funext (linearTorusFlow_eq_add v 1)] using
      (isometry_add_right (fun i ↦ ((1 * v i : ℝ) : UnitAddCircle))).lipschitzWith
  rw [Flow.measureEntropy_flow _ hν, hiso.measureEntropy_eq_zero
    (Flow.mem_flowInvariantProbabilities.1 hν 1), mul_zero]

end TauCeti.MeasureEntropyExamples
