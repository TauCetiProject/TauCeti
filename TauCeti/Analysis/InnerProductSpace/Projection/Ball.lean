/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Chord

/-!
# Ball bounds for orthogonal cylinders

A bound on the horizontal and normal distances to the projections of a point bounds the ambient
distance to that point. This gives a ball containing a cylinder with a bounded normal cross-section,
useful for comparing its mass with ambient ball growth.
-/

public section

open Metric Set

namespace Submodule

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- A cylinder of horizontal radius `R` about the projection of `x`, with normal cross-section
in the closed radius-`B` ball about its normal projection, is contained in `ball x (R + B)`. -/
theorem preimage_orthogonalProjectionOnto_ball_inter_preimage_subset_ball
    (S : Submodule 𝕜 V) [S.HasOrthogonalProjection] (x : V)
    {D : Set Sᗮ} {R B : ℝ} (hD : D ⊆ closedBall (Sᗮ.orthogonalProjectionOnto x) B) :
    S.orthogonalProjectionOnto ⁻¹' ball (S.orthogonalProjectionOnto x) R ∩
      Sᗮ.orthogonalProjectionOnto ⁻¹' D ⊆ ball x (R + B) := by
  intro z hz
  exact mem_ball.mpr ((S.dist_le_dist_orthogonalProjectionOnto_add_dist z x).trans_lt
    (add_lt_add_of_lt_of_le (mem_ball.mp hz.1) (mem_closedBall.mp (hD hz.2))))

end Submodule
