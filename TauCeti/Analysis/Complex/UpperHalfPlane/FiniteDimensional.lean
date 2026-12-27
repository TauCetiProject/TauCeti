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

A complex linear map out of a finite-dimensional normed space is continuous, so composing it
with a holomorphic upper-half-plane map preserves holomorphy. This transfers holomorphy to the
finite coordinate models used by induced vector-valued modular forms.
-/

public section

open scoped UpperHalfPlane Manifold

namespace LinearMap

/-- Applying a complex linear map from a finite-dimensional space preserves holomorphy. -/
theorem comp_mdifferentiable {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (L : E →ₗ[ℂ] Z) {F : ℍ → E} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) F) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Z) (fun τ ↦ L (F τ)) :=
  (LinearMap.toContinuousLinearMap L).differentiable.comp_mdifferentiable hF

end LinearMap
