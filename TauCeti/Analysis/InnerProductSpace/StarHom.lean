/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Inner-product and quadratic norm identities for star-preserving maps

A multiplicative star-preserving map `π` from any type with multiplication and `star` into
bounded operators on a real or complex Hilbert space sends `star f * g` to `(π f)† (π g)`.
Consequently its matrix elements satisfy `⟪ξ, π (star f * g) η⟫ = ⟪π f ξ, π g η⟫`
(`StarHomClass.inner_star_mul_right`), and on the diagonal the squared norm of `π f ξ` equals
`RCLike.re ⟪ξ, π (star f * f) ξ⟫` (`StarHomClass.norm_sq_apply_eq_re_inner_star_mul`).
These identities require no topology, addition, scalar action, unitality, commutativity, or
C⋆-norm on the domain.
-/

public section

open scoped InnerProductSpace

namespace StarHomClass

variable {𝕜 A H F : Type*} [RCLike 𝕜] [Mul A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [FunLike F A (H →L[𝕜] H)] [MulHomClass F A (H →L[𝕜] H)] [StarHomClass F A (H →L[𝕜] H)]

/-- Moving the left factor of a multiplicative star-preserving map across an inner product
takes its `star`: `⟪ξ, π (star f * g) η⟫ = ⟪π f ξ, π g η⟫`. -/
theorem inner_star_mul_right (π : F) (ξ η : H) (f g : A) :
    ⟪ξ, π (star f * g) η⟫_𝕜 = ⟪π f ξ, π g η⟫_𝕜 := by
  simp [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- The squared norm of a represented vector equals the real part of its
quadratic matrix coefficient, for any multiplicative star-preserving map into bounded operators
on a Hilbert space. -/
theorem norm_sq_apply_eq_re_inner_star_mul (π : F) (ξ : H) (f : A) :
    ‖π f ξ‖ ^ 2 = RCLike.re ⟪ξ, π (star f * f) ξ⟫_𝕜 := by
  rw [inner_star_mul_right, inner_self_eq_norm_sq]

end StarHomClass
