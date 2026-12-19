/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Ball bounds for orthogonal cylinders

A bound on the horizontal and normal projections bounds the ambient norm. This gives a ball
containing a cylinder with a bounded normal cross-section, useful for comparing its mass with
ambient ball growth.
-/

public section

open Metric Set

namespace Submodule

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- A cylinder of horizontal radius `R` with normal cross-section contained in the closed
radius-`B` ball is contained in the ambient radius-`R + B` ball. -/
theorem preimage_orthogonalProjectionOnto_ball_inter_preimage_subset_ball
    (S : Submodule 𝕜 V) [S.HasOrthogonalProjection]
    {D : Set Sᗮ} {R B : ℝ} (hD : D ⊆ closedBall 0 B) :
    S.orthogonalProjectionOnto ⁻¹' ball (0 : S) R ∩ Sᗮ.orthogonalProjectionOnto ⁻¹' D ⊆
      ball (0 : V) (R + B) := by
  intro z hz
  have hp := mem_ball_zero_iff.mp hz.1
  have hq := mem_closedBall_zero_iff.mp (hD hz.2)
  apply mem_ball_zero_iff.mpr
  rw [← S.starProjection_add_starProjection_orthogonal z]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hp hq)

end Submodule
