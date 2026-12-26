/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Resolvents close to an orthogonal projection

Let `C` be a bounded operator between Hilbert spaces that is small on a closed subspace `V` and
large on the orthogonal complement of a subspace `S` close to `V`. Then `(1 + C* C)⁻¹` is close to
the orthogonal projection onto `V`. The operator `(1 + C* C)⁻¹` is a continuous function of `C`,
which makes the bound a tool for the measurability of families of subspaces.

## Main results

* `ContinuousLinearMap.norm_ringInverse_one_add_adjoint_comp_self_sub_starProjection_le`
-/

public section

open scoped InnerProductSpace Ring

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Let `C` be a bounded operator with `‖C P_V‖ ≤ a`, let `‖P_S - P_V‖ ≤ b`, and suppose that
`‖v - P_S v‖ ≤ c ‖C v‖` for all `v`, where `P_V` and `P_S` are the orthogonal projections onto `V`
and `S`. Then `(1 + C* C)⁻¹` is at distance at most `a + b + c` from `P_V`. -/
theorem norm_ringInverse_one_add_adjoint_comp_self_sub_starProjection_le (C : E →L[𝕜] F)
    {V S : Submodule 𝕜 E} [V.HasOrthogonalProjection] [S.HasOrthogonalProjection] {a b c : ℝ}
    (ha : ‖C ∘L V.starProjection‖ ≤ a) (hb : ‖S.starProjection - V.starProjection‖ ≤ b)
    (hc : 0 ≤ c) (h : ∀ v, ‖v - S.starProjection v‖ ≤ c * ‖C v‖) :
    ‖(1 + adjoint C ∘L C)⁻¹ʳ - V.starProjection‖ ≤ a + b + c := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hre (u : E) : ‖u‖ ^ 2 + ‖C u‖ ^ 2 = RCLike.re ⟪(1 + adjoint C ∘L C) u, u⟫_𝕜 := by
    simp [inner_add_left, adjoint_inner_left]
  have hunit : IsUnit (1 + adjoint C ∘L C) :=
    isUnit_of_forall_le_norm_inner_map _ one_pos fun u ↦ by
      rw [NNReal.coe_one, mul_one]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans ((hre u).trans_le (RCLike.re_le_norm _))
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  -- The solution `u` of `u + C* C u = w` and its image under `C` are at most as long as `w`.
  set u := (1 + adjoint C ∘L C)⁻¹ʳ w
  have hu : (1 + adjoint C ∘L C) u = w := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]
  have hle : ‖u‖ ^ 2 + ‖C u‖ ^ 2 ≤ ‖w‖ * ‖u‖ := by
    rw [hre, hu]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have huw : ‖u‖ ≤ ‖w‖ := by nlinarith [norm_nonneg u, norm_nonneg w, sq_nonneg ‖C u‖]
  have hCu : ‖C u‖ ≤ ‖w‖ := by nlinarith [norm_nonneg u, norm_nonneg w, norm_nonneg (C u)]
  have hP : ‖V.starProjection (adjoint C (C u))‖ ≤ a * ‖w‖ := by
    have hadj : V.starProjection ∘L adjoint C = adjoint (C ∘L V.starProjection) := by
      rw [adjoint_comp, (isSelfAdjoint_starProjection V).adjoint_eq]
    rw [← comp_apply, hadj]
    refine (le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
  have hSV : ‖(S.starProjection - V.starProjection) u‖ ≤ b * ‖w‖ :=
    (le_opNorm _ _).trans (by gcongr)
  have hS : ‖u - S.starProjection u‖ ≤ c * ‖w‖ := (h u).trans (by gcongr)
  have hsplit : ((1 + adjoint C ∘L C)⁻¹ʳ - V.starProjection) w =
      (S.starProjection - V.starProjection) u - V.starProjection (adjoint C (C u)) +
        (u - S.starProjection u) := by
    have hw : V.starProjection w = V.starProjection u + V.starProjection (adjoint C (C u)) := by
      rw [← map_add, ← hu]
      rfl
    rw [sub_apply, sub_apply, hw]
    abel
  rw [hsplit]
  linarith [norm_add_le ((S.starProjection - V.starProjection) u -
    V.starProjection (adjoint C (C u))) (u - S.starProjection u), norm_sub_le
    ((S.starProjection - V.starProjection) u) (V.starProjection (adjoint C (C u)))]

end ContinuousLinearMap
