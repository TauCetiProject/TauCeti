/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Measurable
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Checks: continuity of evaluations on the unit interval

These examples contrast evaluation at the final time of the unit interval with evaluation at the
time `1` of the half-line. The path `1_{{1}}` of `D([0,1]; ℝ)` is the restriction to `[0,1]` of
`1_{[1, ∞)}`, and both paths jump at `1`. Evaluation at `1` is continuous at `1_{{1}}` on the unit
interval, but it is not continuous at `1_{[1, ∞)}` on the half-line. Consequently, on the unit
interval, weak convergence to the point mass at `1_{{1}}` gives convergence of the laws at the final
time, although the limit path jumps there.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Theorem 12.5(i), p. 134, Theorem 16.6(i), p. 172, and §13, p. 138.
-/

open Filter MeasureTheory Set TauCeti.Cadlag TauCeti.Examples.SkorokhodFiniteDimensional
open scoped NNReal Topology unitInterval

public noncomputable section

namespace TauCeti.Examples.SkorokhodUnitEvaluation

/-- The path `1_{{1}}` of the unit interval, which is `0` before the final time and `1` there. -/
def finalStep : CadlagUnit ℝ := restrictUnit 1 (unitStep 1)

/-- The path `1_{{1}}` is the restriction of `1_{[1, ∞)}` to `[0, 1]`. -/
theorem finalStep_eq_restrictUnit : finalStep = restrictUnit 1 (unitStep 1) := by rfl

/-- The values of `1_{{1}}`. -/
theorem finalStep_apply (t : I) : finalStep t = if t = 1 then 1 else 0 := by
  have h1 : 1 ≤ t ↔ t = 1 := (unitInterval.le_one' (t := t)).ge_iff_eq
  simp [finalStep, unitStep_apply, h1]

-- The path `1_{{1}}` jumps at the final time.
example : ¬ContinuousAt finalStep 1 := by
  have hstop : extendUnit finalStep = unitStep 1 := by
    ext t
    simp [finalStep, unitStep_apply]
  rw [← continuousAt_coe_extendUnit_iff, hstop, unitInterval.toNNReal_one]
  exact not_continuousAt_unitStep one_pos

-- Nevertheless, on the unit interval, evaluation at `1` is continuous at `1_{{1}}`.
example : ContinuousAt (fun f : CadlagUnit ℝ ↦ f 1) finalStep :=
  CadlagUnit.continuousAt_eval_iff.2 (.inl rfl)

-- The laws at the final time converge along every family of laws on `D([0,1]; ℝ)` which converges
-- to the point mass at `1_{{1}}`, although this path jumps at the final time.
example {ι : Type*} {L : Filter ι} {P : ι → ProbabilityMeasure (CadlagUnit ℝ)}
    (h : Tendsto P L (𝓝 (diracProba finalStep))) :
    Tendsto (fun i ↦ (P i).map fun f ↦ f 1) L (𝓝 (diracProba 1)) := by
  simpa [Function.comp_def, ProbabilityMeasure.map_diracProba (CadlagUnit.measurable_eval 1),
    finalStep_apply] using
    ((ProbabilityMeasure.continuous_map CadlagUnit.continuous_eval_one).tendsto _).comp h

-- On the half-line, evaluation at `1` is not continuous at `1_{[1, ∞)}`.
example : ¬ContinuousAt (fun x : Cadlag ℝ ↦ x 1) (unitStep 1) := by
  rw [continuousAt_eval_iff]
  exact not_continuousAt_unitStep one_pos

end TauCeti.Examples.SkorokhodUnitEvaluation
