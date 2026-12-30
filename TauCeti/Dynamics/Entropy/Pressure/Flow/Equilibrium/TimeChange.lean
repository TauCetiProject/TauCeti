/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.Dynamics.Entropy.Pressure.Flow.TimeChange
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Flow.Basic

/-!
# Equilibrium states of time-`t` maps and rescaled flows

Let `ϕ` be a continuous real flow on a compact uniform space with its Borel σ-algebra, and let `F`
be a continuous potential. For any `t > 0`, Abramov's formula, the integral identity
`∫ (∫₀ᵗ F(ϕ s x) ds) dν = t ∫ F dν`, and the pressure scaling law
`topologicalPressure (ϕ t) F_t = t * flowTopologicalPressure ϕ F` multiply the free energy and the
pressure by `t` for every flow-invariant probability `ν`. Hence a flow-invariant probability is an
equilibrium state of `F` for `ϕ` exactly when it is an equilibrium state of the orbit integral
`F_t x = ∫₀ᵗ F(ϕ s x)` for the time-`t` map `ϕ t`.

For the rescaled flow `ϕ.timeChange c` (`c > 0`), the flow-invariant probabilities are unchanged
and its time-one map is `ϕ c` with averaged potential `F_c`, so the equilibrium states of `c • F`
for `ϕ.timeChange c` coincide with those of `F` for `ϕ`. No finiteness of entropy or metric
structure is required.

## Main results

* `Flow.isFlowEquilibriumState_iff_isEquilibriumState_apply`: a probability is a flow equilibrium
  state of `F` for `ϕ` iff it is flow-invariant and an equilibrium state of `F_t` for `ϕ t`
  (`t > 0`).
* `Flow.isFlowEquilibriumState_iff_isEquilibriumState_apply_of_mem`: the equivalence assuming flow
  invariance of the measure.
* `Flow.isFlowEquilibriumState_timeChange_iff` and
  `Flow.setOf_isFlowEquilibriumState_timeChange`: for `c > 0`, `ϕ.timeChange c` with potential
  `c • F` has the same equilibrium states as `ϕ` with potential `F`.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202, Section 3 and Remark 4.5.
-/

public section

open Dynamics MeasureTheory Set TauCeti

namespace Flow

variable {X : Type*} [UniformSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ϕ : Flow ℝ X} {F : C(X, ℝ)} {ν : ProbabilityMeasure X}

/-- For `t > 0`, a probability is a flow equilibrium state of `F` for `ϕ` if and only if it is
flow-invariant and an equilibrium state of the orbit integral `F_t x = ∫ s in 0..t, F (ϕ s x)` for
the time-`t` map `ϕ t`. -/
theorem isFlowEquilibriumState_iff_isEquilibriumState_apply {t : ℝ} (ht : 0 < t) :
    IsFlowEquilibriumState ϕ F ν ↔
      ν ∈ flowInvariantProbabilities ϕ ∧
        IsEquilibriumState (ϕ t) (fun x ↦ ∫ s in (0 : ℝ)..t, F (ϕ s x)) ν := by
  rw [isFlowEquilibriumState_def, isEquilibriumState_def]
  refine and_congr_right fun hν ↦ ?_
  have hinv := flowInvariantProbabilities_subset_invariantProbabilities ϕ t hν
  simp only [hinv, true_and]
  rw [Flow.measureEntropy_flow ϕ hν t, abs_of_pos ht, EReal.coe_ennreal_mul,
    EReal.coe_ennreal_ofReal, max_eq_left ht.le,
    Flow.integral_intervalIntegral_eq_mul_integral ϕ F hν t, EReal.coe_mul,
    ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ht.le) (EReal.coe_ne_top t),
    TauCeti.topologicalPressure_flow_of_pos ϕ F ht, EReal.coe_mul_eq_coe_mul_iff ht.ne']

/-- For a flow-invariant probability `ν` and `t > 0`, `ν` is a flow equilibrium state of `F` for
`ϕ` if and only if it is an equilibrium state of the orbit integral `F_t` for the time-`t` map
`ϕ t`. -/
theorem isFlowEquilibriumState_iff_isEquilibriumState_apply_of_mem
    (hν : ν ∈ flowInvariantProbabilities ϕ) {t : ℝ} (ht : 0 < t) :
    IsFlowEquilibriumState ϕ F ν ↔
      IsEquilibriumState (ϕ t) (fun x ↦ ∫ s in (0 : ℝ)..t, F (ϕ s x)) ν := by
  rw [isFlowEquilibriumState_iff_isEquilibriumState_apply ht, and_iff_right hν]

/-- Speeding a flow up by a factor `c > 0` and scaling the potential by `c` preserves the
equilibrium states. -/
@[simp]
theorem isFlowEquilibriumState_timeChange_iff {c : ℝ} (hc : 0 < c) :
    IsFlowEquilibriumState (ϕ.timeChange c) (c • F) ν ↔ IsFlowEquilibriumState ϕ F ν := by
  rw [isFlowEquilibriumState_iff_timeOne, isFlowEquilibriumState_iff_isEquilibriumState_apply hc,
    flowInvariantProbabilities_timeChange ϕ hc.ne', timeChange_apply, mul_one]
  have hpot : flowTimeOnePotential (ϕ.timeChange c) (c • F) =
      fun x ↦ ∫ s in (0 : ℝ)..c, F (ϕ s x) :=
    funext (flowTimeOnePotential_timeChange ϕ F c)
  rw [hpot]

/-- For `c > 0`, the set of equilibrium states of `c • F` for `ϕ.timeChange c` equals the set of
equilibrium states of `F` for `ϕ`. -/
theorem setOf_isFlowEquilibriumState_timeChange (ϕ : Flow ℝ X) (F : C(X, ℝ)) {c : ℝ}
    (hc : 0 < c) :
    {ν | IsFlowEquilibriumState (ϕ.timeChange c) (c • F) ν} =
      {ν | IsFlowEquilibriumState ϕ F ν} :=
  Set.ext fun _ ↦ isFlowEquilibriumState_timeChange_iff hc

end Flow
