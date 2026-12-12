/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.LevyProcesses.Basic
import TauCeti.Topology.Piecewise

/-!
# A Lévy process in law need not be càdlàg

Let `X` be a Lévy process in law, `U` a random time whose law has no atoms and `V` a random
variable. Changing each path of `X` at the time `U` alone, to the value `V`, gives a process `Y`
with `Y t = X t` off the null event `{U = t}`, so `Y` is again a Lévy process in law, with the
finite-dimensional laws of `X` (`TauCeti.IsLevyProcessInLaw.update`). If the path of `X` is
right-continuous at `U` and `V ≠ X U`, that of `Y` is not
(`ContinuousWithinAt.not_continuousWithinAt_update`): along times decreasing to `U`, `Y` agrees
with `X` and tends to `X U`, whereas `Y U = V`. So the two notions `TauCeti.IsLevyProcessInLaw`
and `TauCeti.IsLevyProcess` differ, and statements about paths need the càdlàg hypothesis.

For example, with `X` a Poisson process all of whose paths are simple counting paths, `U` a uniform
time and `V = -1`, the process `Y` is a Lévy process in law none of whose paths is
right-continuous at `U`.

## Main results

* `TauCeti.exists_isLevyProcessInLaw_forall_not_isRightContinuous`: some probability space
  carries a Lévy process in law, with the triplet `(0, 0, 0)` of the zero process, none of whose
  paths is right-continuous or monotone.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Definition 1.6 and Theorem 11.5.
-/

public section

open MeasureTheory Filter Set Function
open scoped NNReal Topology

namespace TauCeti

/-- **A Lévy process in law need not be càdlàg.** Under the uniform law on `[0, 1]`, the process
`Y t u = 1{u = t}` is a Lévy process in law. Its law at time `1` has the triplet `(0, 0, 0)` of the
zero process, and none of its paths is right-continuous or monotone: each jumps from `0` up to `1`
at the time `u` and back down to `0` just after it. -/
theorem exists_isLevyProcessInLaw_forall_not_isRightContinuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ),
      IsLevyProcessInLaw Y P ∧ HasLevyTriplet (P.map (Y 1)) (LevyTriplet.gaussian 0 0) ∧
        ∀ ω, ¬ IsRightContinuous (Y · ω) ∧ ¬ Monotone (Y · ω) := by
  have hinj : Injective unitInterval.toNNReal := fun a b h ↦
    Subtype.ext (by simpa using congrArg NNReal.toReal h)
  -- The uniform time has no atoms.
  have hU₀ (t : ℝ≥0) : (volume : Measure unitInterval) (unitInterval.toNNReal ⁻¹' {t}) = 0 :=
    ((subsingleton_singleton (a := t)).preimage hinj).measure_zero _
  refine ⟨unitInterval, inferInstance, volume, _,
    (IsLevyProcess.zero (P := volume)).toIsLevyProcessInLaw.update
      unitInterval.toNNReal_continuous.measurable hU₀ (measurable_const (a := (1 : ℝ))), ?_,
    fun ω ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · -- At time `1` the process vanishes off the null event `{u = 1}`.
    have h1 : (fun ω : unitInterval ↦ update ((0 : ℝ≥0 → unitInterval → ℝ) · ω)
        (unitInterval.toNNReal ω) 1 1) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hU₀ 1)] with ω hω
      rw [mem_preimage, mem_singleton_iff] at hω
      exact update_of_ne (Ne.symm hω) _ _
    rw [Measure.map_congr h1]
    simp
  · have : (𝓝[Ioi (unitInterval.toNNReal ω) \ {unitInterval.toNNReal ω}]
        unitInterval.toNNReal ω).NeBot := by
      rw [sdiff_singleton_eq_self (lt_irrefl _)]
      infer_instance
    exact continuousWithinAt_const.not_continuousWithinAt_update one_ne_zero (h _)
  · have := h (le_self_add : unitInterval.toNNReal ω ≤ unitInterval.toNNReal ω + 1)
    norm_num at this

end TauCeti
