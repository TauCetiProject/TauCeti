/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Holomorphy in finite-dimensional coordinates on the upper half-plane
-/

public section

open scoped UpperHalfPlane Manifold

namespace TauCeti.UpperHalfPlane

/-- Applying a finite-dimensional complex linear equivalence preserves holomorphy. -/
theorem mdifferentiable_linearEquiv_comp {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : E ≃ₗ[ℂ] Z) {F : ℍ → E} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) F) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Z) (fun τ ↦ e (F τ)) := by
  exact e.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp_mdifferentiable hF

end TauCeti.UpperHalfPlane
