/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.EvolutionFamily
public import TauCeti.Analysis.ODE.Propagator.OneSidedBound
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The one-sided growth bound for evolution families

On a complete real inner product space `H`, an upper bound `⟪P(r) v, v⟫ ≤ ω ‖v‖²` (the
*one-sided Lipschitz* or *field-of-values* condition) yields the `TauCeti.HasGrowthBound` `(ω, 1)`
for the propagator `TauCeti.propagator P` of a locally integrable operator family `P` satisfying the
bound almost everywhere, and for the constant-generator evolution family
`(t, s) ↦ exp ((t - s) • A)` of a bounded operator `A` satisfying `⟪A v, v⟫ ≤ ω ‖v‖²`,
independently of `‖P(r)‖` and `‖A‖`. When `ω = 0`, the condition `⟪A v, v⟫ ≤ 0` is equivalent to
dissipativity in the sense of `TauCeti.Semigroups.IsDissipative`
(`TauCeti.Semigroups.isDissipative_toPMap_iff_real_inner_nonpos` in
`TauCeti/Analysis/Semigroups/Dissipative/Hilbert.lean`).

The underlying norm bounds along solutions and for propagators and operator exponentials live in
`TauCeti/Analysis/ODE/Propagator/OneSidedBound.lean`.

## Main results

* `TauCeti.hasGrowthBound_propagator_of_inner_le`: the propagator of a locally integrable family
  satisfying `⟪P r v, v⟫ ≤ ω * ‖v‖ ^ 2` almost everywhere has growth bound `(ω, 1)`.
* `TauCeti.hasGrowthBound_exp_smul_of_inner_le`: a constant operator satisfying
  `⟪A v, v⟫ ≤ ω * ‖v‖ ^ 2` has growth bound `(ω, 1)`.
* `TauCeti.hasGrowthBound_exp_smul_zero_of_isDissipative`: a dissipative bounded operator has
  contraction growth bound `(0, 1)`.

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica 19 (2010), 209–286,
  doi:10.1017/S0962492910000048, Example 2.3 (constant-matrix case, with opposite sign convention
  for `A`; the time-dependent version along solutions and for propagators is proved in
  `TauCeti/Analysis/ODE/Propagator/OneSidedBound.lean` and packaged via `TauCeti.HasGrowthBound`
  here).
-/

public section

open MeasureTheory NormedSpace
open scoped InnerProductSpace

noncomputable section

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-sided growth bound for propagators.** If `P : ℝ → H →L[ℝ] H` is locally integrable and
satisfies `⟪P r v, v⟫ ≤ ω * ‖v‖ ^ 2` for almost every `r` and every `v`, then `TauCeti.propagator P`
has growth bound `(ω, 1)`. -/
theorem hasGrowthBound_propagator_of_inner_le {P : ℝ → H →L[ℝ] H} (hP : LocallyIntegrable P)
    {ω : ℝ} (hω : ∀ᵐ r, ∀ v, ⟪P r v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2) :
    HasGrowthBound (propagator P) ω 1 := hasGrowthBound_iff.2 fun s t hst ↦ by
  simpa only [one_mul] using norm_propagator_le_of_inner_le hst
    (hP.integrableOn_isCompact isCompact_Icc) (ae_restrict_of_ae hω)

/-- **One-sided growth bound for constant operators.** If `A : H →L[ℝ] H` satisfies
`⟪A v, v⟫ ≤ ω * ‖v‖ ^ 2` for all `v : H`, then `(t, s) ↦ exp ((t - s) • A)` has growth bound
`(ω, 1)`. -/
theorem hasGrowthBound_exp_smul_of_inner_le {A : H →L[ℝ] H} {ω : ℝ}
    (hA : ∀ v, ⟪A v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2) :
    HasGrowthBound (fun t s ↦ exp ((t - s) • A)) ω 1 := by
  rw [← propagator_const_eq_exp_smul]
  exact hasGrowthBound_propagator_of_inner_le (locallyIntegrable_const A) (.of_forall fun _ ↦ hA)

/-- A dissipative bounded operator `A : H →L[ℝ] H` on a real Hilbert space generates a contraction
evolution family `(t, s) ↦ exp ((t - s) • A)` with growth bound `(0, 1)`. -/
theorem hasGrowthBound_exp_smul_zero_of_isDissipative {A : H →L[ℝ] H}
    (hA : TauCeti.Semigroups.IsDissipative ((A : H →ₗ[ℝ] H).toPMap ⊤)) :
    HasGrowthBound (fun t s ↦ exp ((t - s) • A)) 0 1 :=
  hasGrowthBound_exp_smul_of_inner_le fun v ↦ by
    rw [zero_mul]
    exact (TauCeti.Semigroups.isDissipative_toPMap_iff_real_inner_nonpos
      (A : H →ₗ[ℝ] H)).mp hA v

end TauCeti
