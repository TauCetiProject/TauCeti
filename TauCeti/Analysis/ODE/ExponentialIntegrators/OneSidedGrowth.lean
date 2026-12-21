/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.EvolutionFamily
public import TauCeti.Analysis.ODE.Propagator.OneSided

/-!
# One-sided growth bound for the propagator as an evolution family

`Continuous.hasGrowthBound_propagator_of_inner_le` applies
`TauCeti.norm_le_exp_mul_norm_of_inner_le` to the orbits of the propagator of a continuous
coefficient, using `TauCeti.hasDerivAt_propagator_left`.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.ExponentialIntegrators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ω : ℝ}

/-- The propagator of a continuous coefficient with quadratic form bounded above by
`ω ‖v‖²` has growth bound `(1, ω)`, even when the operator norms are unbounded in time. -/
theorem _root_.Continuous.hasGrowthBound_propagator_of_inner_le {A : ℝ → H →L[ℝ] H}
    (hA : Continuous A) (hω : ∀ r v, ⟪A r v, v⟫ ≤ ω * ‖v‖ ^ 2) :
    HasGrowthBound (propagator A) 1 ω := by
  refine hasGrowthBound_iff.2 fun s t hst ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
  have hd (r : ℝ) : HasDerivAt (fun u ↦ propagator A u s v) (A r (propagator A r s v)) r := by
    simpa using (hasDerivAt_propagator_left hA s r).clm_apply (hasDerivAt_const r v)
  simpa using norm_le_exp_mul_norm_of_inner_le (x := fun u ↦ propagator A u s v)
    (fun r _ ↦ hω r) (fun r _ ↦ (hd r).hasDerivWithinAt) t (right_mem_Icc.2 hst)

end TauCeti.ExponentialIntegrators
