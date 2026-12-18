/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Projections along orthogonal complements

For topologically complementary submodules `K` and `L` of an inner product space, the projection
`K.projectionOntoL L` onto `K` along `L` is the orthogonal projection onto `K` as soon as `L` is
orthogonal to `K` (`Submodule.coe_projectionOntoL_apply_eq_starProjection`). This applies to both
projections of a decomposition `E = K ⊕ Kᗮ`, since `K ≤ Kᗮᗮ`.
-/

public section

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The projection onto `K` along a topological complement `L` orthogonal to `K` is the orthogonal
projection onto `K`. -/
theorem coe_projectionOntoL_apply_eq_starProjection {K L : Submodule 𝕜 E}
    [K.HasOrthogonalProjection] (h : IsTopCompl K L) (hL : L ≤ Kᗮ) (x : E) :
    (K.projectionOntoL L h x : E) = K.starProjection x :=
  (eq_starProjection_of_mem_orthogonal' (K.projectionOntoL L h x).property
    (hL (L.projectionOntoL K h.symm x).property)
    (projection_add_projection_eq_self h.isCompl x).symm).symm

end Submodule
