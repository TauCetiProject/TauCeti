/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Probability.LevyProcesses.Basic

/-!
# A Lévy process in law need not be càdlàg

Let `X` be a Lévy process in law, `U` a random time whose law has no atoms and `V` a random
variable. Changing each path of `X` at the time `U` alone, to the value `V`, gives a process `Y`
with `Y t = X t` off the null event `{U = t}`, so `Y` is again a Lévy process in law, with the
finite-dimensional laws of `X`. If the paths of `X` are right-continuous and `V ≠ X U`, those of
`Y` are not: along times decreasing to `U`, `Y` agrees with `X` and tends to `X U`, whereas
`Y U = V`. So the two notions `TauCeti.IsLevyProcessInLaw` and `TauCeti.IsLevyProcess` differ,
and statements about paths need the càdlàg hypothesis.

For example, with `X` a Poisson process all of whose paths are simple counting paths, `U` a uniform
time and `V = -1`, the process `Y` is a Lévy process in law none of whose paths is
right-continuous at `U`.

## Main results

* `TauCeti.IsLevyProcessInLaw.update`: changing a Lévy process in law at an atomless random time
  gives a Lévy process in law.
* `TauCeti.not_isRightContinuous_update`: changing a path at a single time where it is
  right-continuous destroys right-continuity there.
* `TauCeti.ae_not_isRightContinuous_update`: if almost every path of `X` is right-continuous, as
  for a Lévy process, and `V ≠ X U` almost surely, then almost no path of the changed process is
  right-continuous.
* `TauCeti.exists_isLevyProcessInLaw_forall_not_isRightContinuous`: some probability space
  carries a Lévy process in law none of whose paths is right-continuous.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Definition 1.6 and Theorem 11.5.
-/

public section

open MeasureTheory Filter Set Function
open scoped NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ≥0}
  {V : Ω → ℝ}

/-- **Changing a path at one time.** If `f` is right-continuous at `u` and `c ≠ f u`, then the
path that agrees with `f` except at `u`, where it is `c`, is not right-continuous at `u`. -/
theorem not_isRightContinuous_update {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : ℝ≥0 → E} {u : ℝ≥0} {c : E} (hf : ContinuousWithinAt f (Ioi u) u) (hc : c ≠ f u) :
    ¬ IsRightContinuous (update f u c) := fun hg ↦ by
  -- To the right of `u` the changed path is `f`, so it tends to both `c` and `f u`.
  have h := continuousWithinAt_update_same.1 (hg u)
  rw [sdiff_singleton_eq_self (lt_irrefl u)] at h
  exact hc (tendsto_nhds_unique h hf.tendsto)

/-- **Changing a Lévy process in law at a random time.** If `U` is a random time whose law has no
atoms and `V` is a random variable, then the process equal to `X` except at the time `U`, where it
is `V`, is again a Lévy process in law: at each time `t` it differs from `X t` only on the null
event `{U = t}`. -/
theorem IsLevyProcessInLaw.update (hX : IsLevyProcessInLaw X P) (hU : Measurable U)
    (hU₀ : ∀ t, P (U ⁻¹' {t}) = 0) (hV : Measurable V) :
    IsLevyProcessInLaw (fun t ω ↦ Function.update (X · ω) (U ω) (V ω) t) P := by
  refine hX.congr (fun t ↦ ?_) fun t ↦ ?_
  · simp_rw [update_apply, eq_comm (a := t)]
    exact Measurable.ite (hU (measurableSet_singleton t)) hV (hX.measurable t)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hU₀ t)] with ω hω
    simp [(show U ω ≠ t from hω).symm]

/-- **A process changed at a random time loses right-continuity.** If almost every path of `X` is
right-continuous, as for a Lévy process (`TauCeti.IsLevyProcess.ae_isCadlag`), and almost surely
`V ≠ X U`, then almost no path of the process equal to `X` except at the time `U`, where it is
`V`, is right-continuous: it fails at `U`. With an atomless `U` this process is a Lévy process in
law when `X` is (`TauCeti.IsLevyProcessInLaw.update`). -/
theorem ae_not_isRightContinuous_update (hX : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hV : ∀ᵐ ω ∂P, V ω ≠ X (U ω) ω) :
    ∀ᵐ ω ∂P, ¬ IsRightContinuous (Function.update (X · ω) (U ω) (V ω)) := by
  filter_upwards [hX, hV] with ω h hω using not_isRightContinuous_update (h _) hω

/-- **A Lévy process in law need not be càdlàg.** Under the uniform law on `[0, 1]`, the process
`Y t u = 1{u = t}` is a Lévy process in law, with the laws of the zero process, and none of its
paths is right-continuous. -/
theorem exists_isLevyProcessInLaw_forall_not_isRightContinuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ),
      IsLevyProcessInLaw Y P ∧ ∀ ω, ¬ IsRightContinuous fun t ↦ Y t ω := by
  have hinj : Injective unitInterval.toNNReal := fun a b h ↦
    Subtype.ext (congrArg NNReal.toReal h)
  have hY := (IsLevyProcess.zero (P := (volume : Measure unitInterval))).toIsLevyProcessInLaw
    |>.update unitInterval.toNNReal_continuous.measurable
      (fun t ↦ ((subsingleton_singleton (a := t)).preimage hinj).measure_zero _)
      (measurable_const (a := (1 : ℝ)))
  exact ⟨unitInterval, inferInstance, volume, _, hY, fun ω ↦
    not_isRightContinuous_update continuousWithinAt_const one_ne_zero⟩

end TauCeti
