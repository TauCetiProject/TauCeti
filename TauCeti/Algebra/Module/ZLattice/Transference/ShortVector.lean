/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
import Mathlib.Algebra.Order.Round
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton

/-!
# Transference along a vector of the subgroup

Let `w` be a vector of an additive subgroup `L` of a real inner product space, and `π` the
orthogonal projection onto the hyperplane `(ℝ ∙ w)ᗮ`. The dual of the projected group `π(L)`,
taken inside the hyperplane, consists of vectors of the dual of `L`, which pair with `π x` as with
`x`. So the dual tests of `x` against `L` pass to `π x` against `π(L)` unchanged. An approximation
`π z` of `π x` with `z ∈ L` lifts to `x` by adding the integer multiple of `w` nearest to the
remaining component of `x - z` along `w`. This costs at most `‖w‖² / 4` in squared distance.
This is the step of transference by induction on dimension in which the subgroup has a short
vector.
-/

public section

open Submodule
open scoped RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Submodule ℤ E} {w x : E} {H ε : ℝ}

/-- Reduce approximation by `L` to approximation by its projection to the hyperplane orthogonal to
a vector `w ∈ L`. The dual tests pass to the projection with unchanged radius and tolerance, and
the squared error increases by at most `‖w‖² / 4`. -/
theorem exists_mem_norm_sub_sq_le_of_forall_dual_of_mem (hw : w ∈ L)
    (h : ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ k : ℤ, |⟪y, x⟫ - k| ≤ ε) {B : ℝ}
    (ih : (∀ y ∈ dual (L.map (((ℝ ∙ w)ᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] (ℝ ∙ w)ᗮ).restrictScalars
          ℤ)), ‖y‖ ≤ H → ∃ k : ℤ, |⟪y, (ℝ ∙ w)ᗮ.orthogonalProjectionOnto x⟫ - k| ≤ ε) →
      ∃ z ∈ L.map (((ℝ ∙ w)ᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] (ℝ ∙ w)ᗮ).restrictScalars ℤ),
        ‖(ℝ ∙ w)ᗮ.orthogonalProjectionOnto x - z‖ ^ 2 ≤ B) :
    ∃ z ∈ L, ‖x - z‖ ^ 2 ≤ B + ‖w‖ ^ 2 / 4 := by
  set π := (ℝ ∙ w)ᗮ.orthogonalProjectionOnto
  obtain ⟨_, ⟨z, hz, rfl⟩, hzB⟩ := ih fun y hy hyH ↦ by
    rw [dual_map_orthogonalProjectionOnto, ZLattice.mem_comap] at hy
    rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact h y hy hyH
  -- Correct `z` by the integer multiple of `w` nearest to the component of `x - z` along `w`.
  set k := round (⟪w, x - z⟫ / ‖w‖ ^ 2)
  refine ⟨z + k • w, L.add_mem hz (L.smul_mem k hw), ?_⟩
  have hπ : π (x - (z + k • w)) = π x - π z := by
    rw [map_sub, map_add, map_zsmul,
      orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
  rw [TauCeti.norm_sq_eq_norm_sq_orthogonalProjectionOnto_orthogonal_singleton_add (𝕜 := ℝ) w, hπ,
    Real.norm_eq_abs, sq_abs]
  refine add_le_add hzB ?_
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hw' : 0 < ‖w‖ ^ 2 := by positivity
  set t := ⟪w, x - z⟫ / ‖w‖ ^ 2
  have hinner : ⟪w, x - (z + k • w)⟫ = (t - k) * ‖w‖ ^ 2 := by
    rw [sub_add_eq_sub_sub, inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
      real_inner_self_eq_norm_sq, sub_mul, div_mul_cancel₀ _ hw'.ne']
  have hround : (t - k) ^ 2 ≤ 1 / 4 := by
    have := abs_sub_round t
    rw [← sq_abs]
    nlinarith [abs_nonneg (t - k)]
  rw [hinner, mul_pow, pow_two (‖w‖ ^ 2), ← mul_assoc, mul_div_cancel_right₀ _ hw'.ne']
  nlinarith

end ZLattice
