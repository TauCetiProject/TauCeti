/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Chord

/-!
# Orthogonal sums of two subspaces

Let `U` and `W` be subspaces of an inner product space `E` with `Uᗮ = W`, so that `E` is their
orthogonal sum. This file describes the splitting `U × W ≃ E` by the orthogonal projections onto
`U` and `W`. The results for `W = Uᗮ` are in
`TauCeti.Analysis.InnerProductSpace.Projection.Basic`. Keeping `W` as a separate variable allows the
roles of the two subspaces to be exchanged, since `Uᗮ = W` implies `Wᗮ = U`.

## Main results

* `Submodule.orthogonalProjectionOnto_coe_add_of_orthogonal_eq` and
  `Submodule.orthogonalProjectionOnto_coe_add_of_orthogonal_eq'`: the projections of `x + y`, with
  `x ∈ U` and `y ∈ W`, onto `U` and `W` are `x` and `y`.
* `Submodule.prodEquivOfIsTopCompl_symm_apply_of_orthogonal_eq`: the inverse of the splitting
  `U × W ≃ E` is the pair of orthogonal projections.
* `Submodule.norm_le_add_of_orthogonal_eq`: the norm of a vector is at most the sum of the norms of
  its projections.
-/

public section

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {U W : Submodule 𝕜 E}

/-- A subspace with an orthogonal projection and its orthogonal complement `W` are topological
complements. -/
theorem isTopCompl_of_orthogonal_eq [U.HasOrthogonalProjection] (h : Uᗮ = W) : IsTopCompl U W :=
  h ▸ U.isTopCompl_orthogonal

/-- If `W` is the orthogonal complement of `U`, the projection onto `U` vanishes on `W`. -/
theorem orthogonalProjectionOnto_coe_eq_zero_of_orthogonal_eq [U.HasOrthogonalProjection]
    (h : Uᗮ = W) (y : W) : U.orthogonalProjectionOnto (y : E) = 0 :=
  U.orthogonalProjectionOnto_apply_of_mem_orthogonal (h ▸ y.property)

/-- If `W` is the orthogonal complement of `U`, the projection onto `W` vanishes on `U`. -/
theorem orthogonalProjectionOnto_coe_eq_zero_of_orthogonal_eq' [W.HasOrthogonalProjection]
    (h : Uᗮ = W) (x : U) : W.orthogonalProjectionOnto (x : E) = 0 := by
  subst h
  exact U.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.property

/-- If `W` is the orthogonal complement of `U`, the projection onto `U` of `x + y`, with `x ∈ U` and
`y ∈ W`, is `x`. -/
theorem orthogonalProjectionOnto_coe_add_of_orthogonal_eq [U.HasOrthogonalProjection]
    (h : Uᗮ = W) (x : U) (y : W) : U.orthogonalProjectionOnto (x + y : E) = x := by
  subst h
  exact U.orthogonalProjectionOnto_coe_add x y

/-- If `W` is the orthogonal complement of `U`, the projection onto `W` of `x + y`, with `x ∈ U` and
`y ∈ W`, is `y`. -/
theorem orthogonalProjectionOnto_coe_add_of_orthogonal_eq' [W.HasOrthogonalProjection]
    (h : Uᗮ = W) (x : U) (y : W) : W.orthogonalProjectionOnto (x + y : E) = y := by
  rw [map_add, orthogonalProjectionOnto_coe_eq_zero_of_orthogonal_eq' h,
    W.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]

variable [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]

/-- If `W` is the orthogonal complement of `U`, every vector is the sum of its projections onto `U`
and `W`. -/
theorem orthogonalProjectionOnto_add_of_orthogonal_eq (h : Uᗮ = W) (z : E) :
    (U.orthogonalProjectionOnto z + W.orthogonalProjectionOnto z : E) = z := by
  subst h
  exact U.starProjection_add_starProjection_orthogonal z

/-- If `W` is the orthogonal complement of `U`, the inverse of the splitting `U × W ≃ E` sends a
vector to its orthogonal projections onto `U` and `W`. -/
theorem prodEquivOfIsTopCompl_symm_apply_of_orthogonal_eq (h : Uᗮ = W) (hUW : IsTopCompl U W)
    (z : E) : (U.prodEquivOfIsTopCompl W hUW).symm z =
      (U.orthogonalProjectionOnto z, W.orthogonalProjectionOnto z) := by
  subst h
  rw [coe_symm_prodEquivOfIsTopCompl]
  exact U.prodEquivOfIsCompl_orthogonal_symm_apply z

/-- If `W` is the orthogonal complement of `U`, the norm of a vector is at most the sum of the norms
of its projections onto `U` and `W`. -/
theorem norm_le_add_of_orthogonal_eq (h : Uᗮ = W) (z : E) :
    ‖z‖ ≤ ‖U.orthogonalProjectionOnto z‖ + ‖W.orthogonalProjectionOnto z‖ := by
  subst h
  simpa using U.dist_le_dist_orthogonalProjectionOnto_add_dist z 0

end Submodule
