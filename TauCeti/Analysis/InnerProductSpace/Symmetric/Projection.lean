/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Pythagoras for a symmetric projection

A symmetric idempotent endomorphism `p` of an inner product space
(`LinearMap.IsSymmetricProjection`) is an orthogonal projection, so it splits every vector
orthogonally: `‖y‖² = ‖p y‖² + ‖(1 - p) y‖²`.
This is the operator form of Mathlib's `Submodule.norm_sq_eq_add_norm_sq_projection`, stated for
the operator `p` instead of a subspace with an orthogonal projection. In particular `p` and
`1 - p` do not increase norms. Mathlib's `IsStarProjection.norm_le` gives the first bound only on
a complete space.

## Main results

* `ContinuousLinearMap.isSymmetricProjection_of_apply`: an idempotent self-adjoint continuous
  linear map is a symmetric projection.
* `LinearMap.IsSymmetricProjection.norm_sq_eq_add_norm_sq`: `‖y‖² = ‖p y‖² + ‖(1 - p) y‖²`.
* `LinearMap.IsSymmetricProjection.norm_apply_le`: `‖p y‖ ≤ ‖y‖`.
* `LinearMap.IsSymmetricProjection.norm_sub_apply_le`: `‖y - p y‖ ≤ ‖y‖`.
-/

public section

open scoped InnerProductSpace

namespace LinearMap.IsSymmetricProjection

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A symmetric projection `p` splits the squared norm orthogonally:
`‖y‖² = ‖p y‖² + ‖(1 - p) y‖²`. -/
theorem norm_sq_eq_add_norm_sq {p : E →ₗ[𝕜] E} (hp : p.IsSymmetricProjection) (y : E) :
    ‖y‖ ^ 2 = ‖p y‖ ^ 2 + ‖(1 - p) y‖ ^ 2 := by
  have h_orth : ⟪p y, (1 - p) y⟫_𝕜 = 0 := by
    rw [hp.isSymmetric, ← mul_apply_eq_comp, hp.isIdempotentElem.mul_one_sub_self,
      LinearMap.zero_apply, inner_zero_right]
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth

/-- A symmetric projection does not increase norms: `‖p y‖ ≤ ‖y‖`. -/
theorem norm_apply_le {p : E →ₗ[𝕜] E} (hp : p.IsSymmetricProjection) (y : E) :
    ‖p y‖ ≤ ‖y‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg y)
    ((hp.norm_sq_eq_add_norm_sq y).symm ▸ le_add_of_nonneg_right (sq_nonneg _))

/-- The complementary projection `1 - p` of a symmetric projection does not increase norms:
`‖y - p y‖ ≤ ‖y‖`. -/
theorem norm_sub_apply_le {p : E →ₗ[𝕜] E} (hp : p.IsSymmetricProjection) (y : E) :
    ‖y - p y‖ ≤ ‖y‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg y) ?_
  rw [hp.norm_sq_eq_add_norm_sq y]
  exact le_add_of_nonneg_left (sq_nonneg _)

end LinearMap.IsSymmetricProjection

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A continuous linear map which is idempotent and self-adjoint is a symmetric projection. -/
theorem isSymmetricProjection_of_apply {T : E →L[𝕜] E} (hTT : ∀ y, T (T y) = T y)
    (hT : ∀ a b, ⟪T a, b⟫_𝕜 = ⟪a, T b⟫_𝕜) : (T : E →ₗ[𝕜] E).IsSymmetricProjection :=
  ⟨LinearMap.ext hTT, hT⟩

end ContinuousLinearMap
