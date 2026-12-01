/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Algebra.Module.ZLattice.ShortVectorSpan
import TauCeti.Analysis.InnerProductSpace.Projection.Dimension

/-!
# Coverage and the last successive minimum

A point at a prescribed distance in a direction perpendicular to the span of short vectors
turns a Euclidean covering bound into a bound for the last successive minimum.
-/

public section

open Module Submodule

namespace ZLattice

/-- If every point lies within distance `r` of a vector of `L`, then the last Euclidean
successive minimum of `L` is at most `2 * r`. -/
theorem successiveMin_last_le_two_mul_of_cover {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : Submodule ℤ E} {r : ℝ}
    (hn : 0 < finrank ℝ E) (hcover : ∀ u : E, ∃ x ∈ L, ‖u - x‖ ≤ r) :
    successiveMin L (ConvexBody.closedUnitBall E) ⟨finrank ℝ E - 1, by omega⟩ ≤ 2 * r := by
  have hr : 0 ≤ r := by
    obtain ⟨x, _, hx⟩ := hcover 0
    exact (norm_nonneg _).trans hx
  apply le_of_forall_gt fun t ht ↦ ?_
  let U := shortVectorSpan L t
  have hU : U = ⊤ := by
    by_contra hproper
    have hdim : finrank ℝ U + finrank ℝ (⊥ : Submodule ℝ E) < finrank ℝ E := by
      simpa using Submodule.finrank_lt hproper
    have ht₀ : 0 ≤ t / 2 := by linarith
    obtain ⟨u, hu, hun⟩ := U.exists_mem_orthogonal_inf_norm_eq_of_finrank_add_lt _ hdim ht₀
    obtain ⟨v, hv, hvd⟩ := hcover u
    have hvlt : ‖v‖ < t := by linarith [norm_le_norm_sub_add v u, norm_sub_rev v u]
    have hp := (Submodule.mem_orthogonal' U u).mp hu.1 v (mem_shortVectorSpan hv hvlt)
    have hdist : ‖u‖ ≤ ‖u - v‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      nlinarith only [norm_sub_sq_eq_norm_sq_add_norm_sq_real hp, sq_nonneg ‖v‖]
    linarith
  have hspan : span ℝ (L : Set E) = ⊤ := by
    rw [← top_le_iff, ← hU]
    exact shortVectorSpan_le_iff.mpr fun _ hx _ ↦ subset_span hx
  have hlt : finrank ℝ E - 1 < finrank ℝ U := by rw [hU, finrank_top]; omega
  have hbody : ConvexBody.closedBall (0 : E) 1 zero_le_one = ConvexBody.closedUnitBall E := by
    ext x
    rw [ConvexBody.coe_closedBall, ConvexBody.coe_closedUnitBall]
  rw [← hbody]
  exact (successiveMin_closedBall_lt_iff L hspan ⟨finrank ℝ E - 1, by omega⟩ t).2 hlt

end ZLattice
