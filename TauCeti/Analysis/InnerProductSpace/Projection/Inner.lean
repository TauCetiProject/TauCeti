/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Inner products against vectors of the subspace

For a subspace `K` admitting an orthogonal projection and a vector `a ∈ K`, the projection onto
`K` may be dropped from either side of an inner product with `a`:
`⟪a, K.starProjection y⟫ = ⟪a, y⟫` and `⟪K.starProjection y, a⟫ = ⟪y, a⟫`. Mathlib's
`Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right` and
`Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left` state these for the subtype-valued
projection and a vector of the subtype.
-/

public section

open scoped InnerProductSpace

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {K : Submodule 𝕜 E} [K.HasOrthogonalProjection] {a : E}

/-- Testing against a vector of `K`, the orthogonal projection onto `K` may be dropped. -/
theorem inner_starProjection_right_of_mem (ha : a ∈ K) (y : E) :
    ⟪a, K.starProjection y⟫_𝕜 = ⟪a, y⟫_𝕜 := by
  rw [← K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr ha]

/-- Tested against a vector of `K`, the orthogonal projection onto `K` may be dropped. -/
theorem inner_starProjection_left_of_mem (ha : a ∈ K) (y : E) :
    ⟪K.starProjection y, a⟫_𝕜 = ⟪y, a⟫_𝕜 := by
  rw [K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr ha]

end Submodule
