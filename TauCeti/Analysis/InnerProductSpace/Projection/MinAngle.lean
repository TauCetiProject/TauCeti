/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# The least angle between two subspaces

For two subspaces `U` and `W` of a real inner product space, `U.minAngle W` is the infimum of the
angles between nonzero vectors of `U` and nonzero vectors of `W`. Its sine measures how well the
two subspaces are separated: if every `u ∈ U` satisfies `‖u‖ ≤ K ‖u - w‖` for all `w ∈ W`, then
`K⁻¹ ≤ sin (U.minAngle W)`.

## Main definitions

* `Submodule.minAngle`: the least angle between nonzero vectors of two subspaces.

## Main results

* `Submodule.minAngle_comm`: the least angle is symmetric.
* `Submodule.inv_le_sin_minAngle`: a lower bound for the sine of the least angle.
* `Submodule.minAngle_bot_left`, `Submodule.minAngle_bot_right`: the least angle is `0`, by
  convention, when one of the subspaces is zero.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Theorem 4.2(c), p. 39.
-/

public section

open InnerProductGeometry
open scoped Real RealInnerProductSpace

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W : Submodule ℝ E}

/-- The least angle between two subspaces `U` and `W` of a real inner product space: the infimum of
the angles between a nonzero vector of `U` and a nonzero vector of `W`. If one of the subspaces is
zero there are no such pairs, and the value is `0`. -/
noncomputable def minAngle (U W : Submodule ℝ E) : ℝ :=
  sInf {θ | ∃ u ∈ U, ∃ w ∈ W, u ≠ 0 ∧ w ≠ 0 ∧ angle u w = θ}

variable (U W) in
/-- Unfolding `Submodule.minAngle`. -/
theorem minAngle_def :
    U.minAngle W = sInf {θ | ∃ u ∈ U, ∃ w ∈ W, u ≠ 0 ∧ w ≠ 0 ∧ angle u w = θ} := (rfl)

variable (U W) in
/-- The least angle is symmetric in the two subspaces. -/
theorem minAngle_comm : U.minAngle W = W.minAngle U := by
  rw [minAngle_def, minAngle_def]
  congr 1
  ext θ
  constructor
  all_goals
    rintro ⟨u, hu, w, hw, hu0, hw0, rfl⟩
    exact ⟨w, hw, u, hu, hw0, hu0, angle_comm _ _⟩

variable (U) in
/-- By convention the least angle with the zero subspace is `0`. -/
@[simp]
theorem minAngle_bot_right : U.minAngle ⊥ = 0 := by
  simp +contextual [minAngle_def]

variable (W) in
/-- By convention the least angle with the zero subspace is `0`. -/
@[simp]
theorem minAngle_bot_left : (⊥ : Submodule ℝ E).minAngle W = 0 := by
  rw [minAngle_comm, minAngle_bot_right]

/-- The least angle is at most the angle between any two nonzero vectors of the subspaces. -/
theorem minAngle_le_angle {u w : E} (hu : u ∈ U) (hw : w ∈ W) (hu0 : u ≠ 0) (hw0 : w ≠ 0) :
    U.minAngle W ≤ angle u w :=
  csInf_le ⟨0, by rintro _ ⟨u, -, w, -, -, -, rfl⟩; exact angle_nonneg _ _⟩
    ⟨u, hu, w, hw, hu0, hw0, rfl⟩

/-- **Lower bound for the sine of the least angle.** If `U` and `W` are nonzero subspaces and
`‖u‖ ≤ K ‖u - w‖` for all `u ∈ U` and `w ∈ W`, then `K⁻¹ ≤ sin (U.minAngle W)`. -/
theorem inv_le_sin_minAngle (hU : U ≠ ⊥) (hW : W ≠ ⊥) {K : ℝ}
    (h : ∀ u ∈ U, ∀ w ∈ W, ‖u‖ ≤ K * ‖u - w‖) : K⁻¹ ≤ Real.sin (U.minAngle W) := by
  set S := {θ | ∃ u ∈ U, ∃ w ∈ W, u ≠ 0 ∧ w ≠ 0 ∧ angle u w = θ}
  have hne : S.Nonempty := by
    obtain ⟨u, hu, hu0⟩ := U.exists_mem_ne_zero_of_ne_bot hU
    obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨_, u, hu, w, hw, hu0, hw0, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨u, -, w, -, -, -, rfl⟩; exact angle_nonneg _ _⟩
  -- The bound holds for every single angle, by projecting `u` onto the line of `w`.
  have hS : S ⊆ {θ | K⁻¹ ≤ Real.sin θ} := by
    rintro _ ⟨u, hu, w, hw, hu0, hw0, rfl⟩
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
    set v := (⟪u, w⟫ / ‖w‖ ^ 2) • w
    have hsq : ‖u - v‖ ^ 2 = (‖u‖ * Real.sin (angle u w)) ^ 2 := by
      rw [mul_pow, Real.sin_sq, cos_angle, norm_sub_sq_real, inner_smul_right, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    have hv : ‖u - v‖ = ‖u‖ * Real.sin (angle u w) :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hu'.le (sin_angle_nonneg _ _))).1 hsq
    have hle := h u hu v (W.smul_mem _ hw)
    rw [hv, mul_left_comm] at hle
    have h1 : 1 ≤ K * Real.sin (angle u w) := (le_mul_iff_one_le_right hu').1 hle
    have hK : 0 < K := by
      by_contra! hK
      linarith [mul_nonpos_of_nonpos_of_nonneg hK (sin_angle_nonneg u w)]
    exact (inv_le_iff_one_le_mul₀' hK).2 h1
  exact closure_minimal hS (isClosed_le continuous_const Real.continuous_sin)
    (csInf_mem_closure hne hbdd)

end Submodule
