/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Velocity of a curve in a product manifold

The product tangent equivalence sends the velocity to the velocities of the two projections.
-/

public section

open scoped Manifold

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners 𝕜 F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- At a differentiable parameter, the velocity of a product curve splits into the velocities
of its coordinate curves. -/
theorem tangentSpaceProdEquiv_curveVelocity {q : 𝕜 → N × M} {s : 𝕜}
    (hq : MDifferentiableAt 𝓘(𝕜) (J.prod I) q s) :
    tangentSpaceProdEquiv (q s) (curveVelocity (J.prod I) q s) =
      (curveVelocity J (Prod.fst ∘ q) s, curveVelocity I (Prod.snd ∘ q) s) := by
  apply Prod.ext
  · simpa only [tangentSpaceProdEquiv_apply, curveVelocity_apply, Function.comp_def] using
      (hq.mfderiv_fst_apply (1 : 𝕜)).symm
  · simpa only [tangentSpaceProdEquiv_apply, curveVelocity_apply, Function.comp_def] using
      (hq.mfderiv_snd_apply (1 : 𝕜)).symm

/-- The first component of the product velocity is the ordinary derivative of the scalar
coordinate. -/
theorem tangentSpaceProdEquiv_curveVelocity_of_hasDerivAt_fst {q : 𝕜 → 𝕜 × M} {s c : 𝕜}
    (hq : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod I) q s)
    (hc : HasDerivAt (Prod.fst ∘ q) c s) :
    tangentSpaceProdEquiv (q s) (curveVelocity (𝓘(𝕜).prod I) q s) =
      (c, curveVelocity I (Prod.snd ∘ q) s) := by
  rw [tangentSpaceProdEquiv_curveVelocity hq, curveVelocity_eq_deriv, hc.deriv]
  -- The tangent space of the scalar model is definitionally the scalar field.
  rfl

end TauCeti.Manifold
