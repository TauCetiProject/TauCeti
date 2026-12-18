/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.GraphSubspace
import Mathlib.Tactic.Abel

/-!
# Affine comparison planes in orthogonal graph coordinates

The graph of a bounded slope `Y : S →L[𝕜] Sᗮ` and an offset `b : Sᗮ` is an affine translate
of a graph subspace with the same rank as `S`. Its distance from a point is bounded by the
vertical residual, and its direction differs from `S` by at most `‖Y‖` in projection gap.
-/

public section

noncomputable section

namespace Submodule

open ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- All affine graphs with slope `Y` over `S` share the graph subspace of the angular extension
of `Y` as their direction `T`. This subspace has the same rank as `S`.
The projection gap between `S` and `T` is at most `‖Y‖`. For every offset `b`, the distance to the
affine plane `b + T`, measured by the orthogonal projection of `x - b` onto `Tᗮ`, is bounded by
the norm of the vertical residual. -/
theorem exists_affineGraphPlane (S : Submodule 𝕜 E) [CompleteSpace S]
    (Y : S →L[𝕜] Sᗮ) :
    ∃ (T : Submodule 𝕜 E) (_ : CompleteSpace T),
      T = S.graphSubspace (Sᗮ.subtypeL ∘L Y ∘L S.orthogonalProjectionOnto) ∧
        Module.rank 𝕜 T = Module.rank 𝕜 S ∧ projectionGap S T ≤ ‖Y‖ ∧
        ∀ (b : Sᗮ) (x : E), ‖Tᗮ.starProjection (x - (b : E))‖ ≤
          ‖Sᗮ.orthogonalProjectionOnto x - (b + Y (S.orthogonalProjectionOnto x))‖ := by
  let X := Sᗮ.subtypeL ∘L Y ∘L S.orthogonalProjectionOnto
  have hX : S.IsAngularOperator X :=
    S.isAngularOperator_subtypeL_comp_comp_orthogonalProjectionOnto Y
  let T := S.graphSubspace X
  let hT : CompleteSpace T := hX.completeSpace_graphSubspace
  have hnorm : ‖X‖ ≤ ‖Y‖ := by
    refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    exact (Y.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (S.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg _))
  have hrank := rank_eq_of_projectionGap_lt_one S T hX.projectionGap_graphSubspace_lt_one
  refine ⟨T, hT, rfl, hrank.symm, ?_, ?_⟩
  · rw [hX.projectionGap_graphSubspace]
    have hs : 1 ≤ √(1 + ‖X‖ ^ 2) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    exact (div_le_self (norm_nonneg _) hs).trans hnorm
  · intro b x
    have hg : S.starProjection x + X x ∈ T := by
      rw [← hX.apply_starProjection x]
      exact add_apply_mem_graphSubspace (S.starProjection_apply_mem x)
    have he : x - (b : E) - (S.starProjection x + X x) =
        ((Sᗮ.orthogonalProjectionOnto x - (b + Y (S.orthogonalProjectionOnto x)) : Sᗮ) : E) := by
      conv_lhs =>
        arg 1
        arg 1
        rw [← S.starProjection_add_starProjection_orthogonal x]
      simp only [X, comp_apply, subtypeL_apply, Submodule.coe_sub, coe_add,
        coe_orthogonalProjectionOnto_apply]
      abel
    rw [Tᗮ.norm_starProjection_eq_infDist, T.orthogonal_orthogonal]
    exact (Metric.infDist_le_dist_of_mem hg).trans_eq (by rw [dist_eq_norm, he]; rfl)

end Submodule
