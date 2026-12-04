/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The hat operator of a linear design

`LinearMap.hatOperator` is the orthogonal projection onto the range of a design. It
uses Mathlib’s `Submodule.starProjection` and requires no rank condition on the design.
`LinearMap.hatOperator_apply_design` shows it fixes fitted vectors, and
`LinearMap.isSymmetricProjection_hatOperator` gives symmetry and idempotence.

For the classical matrix formulation, see Shalizi, *The Truth About Linear Regression*, §12.3.
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  (X : E →ₗ[𝕜] F) [X.range.HasOrthogonalProjection]

/-- The hat operator of `X` projects onto `X.range`, provided that range admits an orthogonal
projection, as is the case when `F` is finite-dimensional. -/
noncomputable def hatOperator : F →L[𝕜] F :=
  X.range.starProjection

/-- Applying the hat operator of `X` gives the orthogonal projection onto `X.range`. -/
@[simp]
theorem hatOperator_apply (y : F) : hatOperator X y = X.range.starProjection y := by
  rfl

/-- The hat operator of `X` fixes every fitted vector `X b`. -/
theorem hatOperator_apply_design (b : E) : hatOperator X (X b) = X b := by
  have hb : X b ∈ X.range := mem_range_self X b
  rw [hatOperator_apply]
  exact Submodule.starProjection_eq_self_iff.mpr hb

/-- The hat operator of `X` is a symmetric, idempotent endomorphism. -/
theorem isSymmetricProjection_hatOperator : (hatOperator X).IsSymmetricProjection :=
  Submodule.isSymmetricProjection_starProjection X.range

end LinearMap
