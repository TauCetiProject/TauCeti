/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import TauCeti.Analysis.Calculus.FDeriv.Submodule
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Derivatives of curves in a closed submodule

A curve valued in a closed submodule has its derivative in that submodule.
The intrinsic derivative and the ambient derivative agree under inclusion.
-/

public section

open Filter Topology

namespace Submodule

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A curve whose values lie in a closed submodule has derivative in that submodule. -/
theorem deriv_mem_of_forall_mem (U : Submodule 𝕜 F) (hU : IsClosed (U : Set F))
    {f : 𝕜 → F} (hf : ∀ x, f x ∈ U) (x : 𝕜) : deriv f x ∈ U := by
  simpa only [fderiv_apply_one_eq_deriv] using
    TauCeti.fderiv_apply_mem_of_eventually_sub_mem hU
      (Eventually.of_forall fun y ↦ U.sub_mem (hf y) (hf x)) (1 : 𝕜)

/-- Inclusion of a closed submodule commutes with the derivative of a curve. -/
theorem coe_deriv (U : Submodule 𝕜 F) (hU : IsClosed (U : Set F))
    (g : 𝕜 → U) (x : 𝕜) : ((deriv g x : U) : F) = deriv (fun y ↦ (g y : F)) x := by
  by_cases hg : DifferentiableAt 𝕜 g x
  · exact (U.subtypeL.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt).deriv.symm
  · have hg' : ¬ DifferentiableAt 𝕜 (fun y ↦ (g y : F)) x :=
      fun h ↦ hg (hU.differentiableAt_submodule_iff.mpr h)
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hg',
      Submodule.coe_zero]

end Submodule
