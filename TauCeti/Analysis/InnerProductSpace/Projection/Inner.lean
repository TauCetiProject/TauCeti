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
projection and a vector of the subtype. This also identifies the inner product of
differences for a map compressed to a subspace and transported by a linear isometry.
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

/-- Compressing a map to a subspace and transporting it by a linear isometry preserves its
inner product of differences with the displacement. In particular it preserves dissipativity. -/
theorem inner_sub_orthogonalProjectionOnto_conj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (e : K ≃ₗᵢ[𝕜] H) (f : E → E) (u v : H) :
    ⟪e (K.orthogonalProjectionOnto (f (e.symm u : E))) -
      e (K.orthogonalProjectionOnto (f (e.symm v : E))), u - v⟫_𝕜 =
    ⟪f (e.symm u : E) - f (e.symm v : E), (e.symm u : E) - (e.symm v : E)⟫_𝕜 := by
  have h : u - v = e (e.symm u - e.symm v) := by
    rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
  rw [← map_sub, ← map_sub, h, e.inner_map_map,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, Submodule.coe_sub]

end Submodule
