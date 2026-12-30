/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.ScalarSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Linear transport as a hyperbolic system

Linear transport `∂ₜu + c ∂ₓu = 0` is the scalar conservation law with flux `c u`. It is strictly
hyperbolic with constant speed `c`, and its field is linearly degenerate, so it has no
rarefaction fans: this is the negative control of the classification of characteristic fields.

## Main definitions

* `TauCeti.transportFlux c`: the flux `c u` of linear transport.

## Main statements

* `TauCeti.isStrictlyHyperbolicOn_transport`, `TauCeti.isLinearlyDegenerateOn_transport`,
  `TauCeti.not_isRarefactionFan_transport`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, § 2.1.
-/

public section

open Set

namespace TauCeti

/-- The flux `c u` of linear transport with speed `c`, as a system with one component. -/
def transportFlux (c : ℝ) (u : Fin 1 → ℝ) : Fin 1 → ℝ := c • u

/-- Unfolds `TauCeti.transportFlux`. -/
@[simp]
theorem transportFlux_apply (c : ℝ) (u : Fin 1 → ℝ) : transportFlux c u = c • u :=
  (rfl)

/-- **Linear transport is strictly hyperbolic**, with constant speed `c` and eigenvector `1`. -/
theorem isStrictlyHyperbolicOn_transport (c : ℝ) :
    IsStrictlyHyperbolicOn (transportFlux c) univ (fun _ _ ↦ c) scalarEigenvector := by
  have h (u : Fin 1 → ℝ) :
      HasFDerivAt (transportFlux c) (c • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) u :=
    (hasFDerivAt_id u).const_smul c
  refine isStrictlyHyperbolicOn_scalar isOpen_univ (contDiff_const_smul c).contDiffOn
    fun u _ _ ↦ ?_
  simp [(h u).fderiv]

/-- **The field of linear transport is linearly degenerate.** -/
theorem isLinearlyDegenerateOn_transport (c : ℝ) (k : Fin 1) :
    IsLinearlyDegenerateOn (fun _ _ ↦ c) scalarEigenvector k univ :=
  isLinearlyDegenerateOn_of_forall_eq fun _ ↦ rfl

/-- **Linear transport has no rarefaction fans.** -/
theorem not_isRarefactionFan_transport (c : ℝ) (k : Fin 1) (W : ℝ → Fin 1 → ℝ) (σ τ : ℝ) :
    ¬IsRarefactionFan (fun _ _ ↦ c) scalarEigenvector k W σ τ :=
  (isLinearlyDegenerateOn_transport c k).not_isRarefactionFan (mem_univ _)
    (differentiableAt_const c)

end TauCeti
