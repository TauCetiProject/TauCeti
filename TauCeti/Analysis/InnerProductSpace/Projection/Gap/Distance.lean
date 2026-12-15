/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap

/-!
# The distance gap equals the projection gap

In an inner product space, the distance from a vector `u` to a subspace `W` with an orthogonal
projection is the norm `‖P_{Wᗮ} u‖` of its component orthogonal to `W`. Hence the directed
distance gap `sup {dist(u, W) : u ∈ U, ‖u‖ = 1}` from `U` to `W` is the operator norm
`‖P_{Wᗮ} P_U‖`, the directed projection gap, and the distance gap is `‖P_U - P_W‖`.

## Main results

* `Submodule.directedGap_eq_directedProjectionGap`: `δ(U, W) = ‖P_{Wᗮ} P_U‖`.
* `Submodule.gap_eq_projectionGap`: `max (δ(U, W)) (δ(W, U)) = ‖P_U - P_W‖`.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, the definitions of the gap and of the directed gap, p. 49.
* A. Ern, J.-L. Guermond, *Finite Elements II*, Texts in Applied Mathematics 73, Springer, 2021,
  §48.1.1, p. 334.
-/

public section

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U W : Submodule 𝕜 E) [W.HasOrthogonalProjection]

/-- **The distance gap is the projection gap**: for subspaces `U` and `W` of an inner product
space with orthogonal projections, the directed distance gap
`sup {dist(u, W) : u ∈ U, ‖u‖ = 1}` equals the directed projection gap `‖P_{Wᗮ} P_U‖`. -/
theorem directedGap_eq_directedProjectionGap [U.HasOrthogonalProjection] :
    directedGap U W = directedProjectionGap U W := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  -- The distance from `u` to `W` is the norm of the component of `u` orthogonal to `W`.
  have hdist (u : E) : ‖Wᗮ.starProjection u‖ = Metric.infDist u W := by
    rw [Wᗮ.norm_starProjection_eq_infDist, orthogonal_orthogonal]
  refine le_antisymm ?_ ?_
  · refine (directedGap_le_iff (directedProjectionGap_nonneg U W)).2 fun u hu ↦ ?_
    rw [← hdist]
    exact (directedProjectionGap_le_iff U W (directedProjectionGap_nonneg U W)).1 le_rfl u hu
  · refine (directedProjectionGap_le_iff U W (directedGap_nonneg U W)).2 fun u hu ↦ ?_
    rw [hdist]
    exact infDist_le_directedGap_mul_norm hu

/-- The distance gap between two subspaces of an inner product space with orthogonal projections
is the projection gap `‖P_U - P_W‖`. -/
theorem gap_eq_projectionGap [U.HasOrthogonalProjection] : gap U W = projectionGap U W := by
  rw [gap_def, projectionGap_eq_max, directedGap_eq_directedProjectionGap,
    directedGap_eq_directedProjectionGap]

end Submodule
