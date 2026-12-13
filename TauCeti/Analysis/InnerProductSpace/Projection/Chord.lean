/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Chord bounds and orthogonal projection

A normal chord bound strictly below one gives a quantitative lower bound on horizontal
projection. This estimate is shared by Lipschitz graph selection and cone rectifiability.
-/

public section

open Set

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (S : Submodule 𝕜 E) [S.HasOrthogonalProjection]

/-- The distance between horizontal projections is the norm of the projected difference. -/
theorem dist_orthogonalProjectionOnto (x y : E) :
    dist (S.orthogonalProjectionOnto x) (S.orthogonalProjectionOnto y) =
      ‖S.starProjection (x - y)‖ := by
  simp only [dist_eq_norm, ← map_sub, ← Submodule.norm_coe,
    coe_orthogonalProjectionOnto_apply]

/-- Distance is bounded by the sum of the distances between the two orthogonal components. -/
theorem dist_le_dist_orthogonalProjectionOnto_add_dist (x y : E) :
    dist x y ≤ dist (S.orthogonalProjectionOnto x) (S.orthogonalProjectionOnto y) +
      dist (Sᗮ.orthogonalProjectionOnto x) (Sᗮ.orthogonalProjectionOnto y) := by
  have h := norm_add_le (S.starProjection (x - y)) (Sᗮ.starProjection (x - y))
  rw [S.starProjection_add_starProjection_orthogonal] at h
  simpa only [S.dist_orthogonalProjectionOnto, Sᗮ.dist_orthogonalProjectionOnto,
    dist_eq_norm] using h

/-- A normal chord bound with constant `θ < 1` makes horizontal projection antilipschitz,
with inverse Lipschitz constant `(1 - θ)⁻¹`. No finite-dimensionality is required. -/
theorem antilipschitzWith_domRestrict_orthogonalProjectionOnto_of_normalChord_le_mul_dist
    {A : Set E} {θ : ℝ}
    (hθ : θ < 1)
    (h : ∀ x ∈ A, ∀ y ∈ A, ‖Sᗮ.starProjection (x - y)‖ ≤ θ * dist x y) :
    AntilipschitzWith (Real.toNNReal (1 - θ))⁻¹ (A.domRestrict S.orthogonalProjectionOnto) := by
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  rw [NNReal.coe_inv, Real.coe_toNNReal _ (sub_pos.2 hθ).le,
    ← div_eq_inv_mul, le_div_iff₀' (sub_pos.2 hθ)]
  have hnormal : dist (Sᗮ.orthogonalProjectionOnto (x : E))
      (Sᗮ.orthogonalProjectionOnto (y : E)) ≤ θ * dist (x : E) (y : E) := by
    simpa only [Sᗮ.dist_orthogonalProjectionOnto] using h x x.property y y.property
  have htri := S.dist_le_dist_orthogonalProjectionOnto_add_dist (x : E) (y : E)
  have hbound : (1 - θ) * dist (x : E) (y : E) ≤
      dist (S.orthogonalProjectionOnto (x : E)) (S.orthogonalProjectionOnto (y : E)) := by
    linarith
  simpa only [Subtype.dist_eq, domRestrict_apply] using hbound

end Submodule
