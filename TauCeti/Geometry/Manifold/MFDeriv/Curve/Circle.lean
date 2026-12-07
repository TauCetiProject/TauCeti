/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Speed of a circle

The angular parametrization of a Euclidean circle has constant speed equal to its absolute radius.
-/

public section

open Bundle Manifold
open scoped Manifold

namespace TauCeti.Manifold

/-- The angular parametrization `circleMap c R` has constant speed `|R|`. -/
-- Simplify before `curveVelocity_eq_deriv` rewrites the velocity inside the norm.
@[simp↓]
theorem norm_curveVelocity_circleMap (c : ℂ) (R θ : ℝ) :
    ‖curveVelocity 𝓘(ℝ, ℂ) (circleMap c R) θ‖ = |R| := by
  rw [norm_tangentSpace_vectorSpace, curveVelocity_eq_deriv]
  -- The derivative is typed in ℂ, so rewriting through `fromTangentSpace_apply` fails to match.
  -- Use the canonical identification of the tangent space of ℂ with ℂ to read its norm.
  change ‖deriv (circleMap c R) θ‖ = |R|
  simp

end TauCeti.Manifold
