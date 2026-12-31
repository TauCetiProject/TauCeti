/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
import TauCeti.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# The least angle between two subspaces

For two subspaces `U` and `W` of a real inner product space, `U.minAngle W` is the infimum of the
angles between nonzero vectors of `U` and nonzero vectors of `W`. In finite dimension and for
`W ≠ 0` it is the last of the principal angles from `U` to `W` (`Submodule.principalAngles`), and
its sine, the minimal stretch of the orthogonal projection of `U` onto `Wᗮ`, measures how well the
two subspaces are separated. Unlike the list of principal angles, it is symmetric without assuming
`dim U = dim W`.

## Main definitions

* `Submodule.minAngle`: the least angle between nonzero vectors of two subspaces.

## Main results

* `Submodule.minAngle_comm`: the least angle is symmetric.
* `Submodule.le_minAngle_iff`: the lower bounds of the angles, for nonzero subspaces.
* `Submodule.minAngle_eq_principalAngles`: for `W ≠ 0`, the least angle is the last principal angle.
* `Submodule.sin_minAngle_eq_minimalStretch`: for `W ≠ 0`, its sine is the least principal sine.
* `Submodule.minAngle_pos_iff`: the least angle of nonzero subspaces is positive exactly when they
  are disjoint.
* `Submodule.sin_minAngle_mul_norm_le_norm_add`: `‖u‖ sin θ ≤ ‖u + w‖` for `u ∈ U` and `w ∈ W`,
  where `θ` is the least angle.
* `Submodule.norm_projectionL_eq_inv_sin_minAngle`: the norm of the projection onto `U` along a
  complement `W ≠ 0` is the inverse of the sine of the least angle.
* `Submodule.log_norm_projectionL`: the logarithmic form, valid also for `W = 0`.
* `Submodule.minAngle_bot_left`, `Submodule.minAngle_bot_right`: the least angle is `0`, by
  convention, when one of the subspaces is zero.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Theorem 4.2(c), p. 39.
-/

public section

open InnerProductGeometry Module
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

/-- The least angle between two nonzero subspaces is at least `θ` if and only if the angle between
any two of their nonzero vectors is. -/
theorem le_minAngle_iff (hU : U ≠ ⊥) (hW : W ≠ ⊥) {θ : ℝ} :
    θ ≤ U.minAngle W ↔ ∀ u ∈ U, ∀ w ∈ W, u ≠ 0 → w ≠ 0 → θ ≤ angle u w := by
  obtain ⟨u, hu, hu0⟩ := U.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hW
  refine ⟨fun h u hu w hw hu0 hw0 ↦ h.trans (minAngle_le_angle hu hw hu0 hw0), fun h ↦
    le_csInf ⟨_, u, hu, w, hw, hu0, hw0, rfl⟩ ?_⟩
  rintro _ ⟨u, hu, w, hw, hu0, hw0, rfl⟩
  exact h u hu w hw hu0 hw0

variable (U W) in
/-- The least angle is nonnegative. -/
theorem minAngle_nonneg : 0 ≤ U.minAngle W :=
  Real.sInf_nonneg <| by rintro _ ⟨u, -, w, -, -, -, rfl⟩; exact angle_nonneg _ _

variable (U W) in
/-- The least angle is at most a right angle. -/
theorem minAngle_le_pi_div_two : U.minAngle W ≤ π / 2 := by
  rcases eq_or_ne U ⊥ with rfl | hU
  · simpa using Real.pi_div_two_pos.le
  rcases eq_or_ne W ⊥ with rfl | hW
  · simpa using Real.pi_div_two_pos.le
  obtain ⟨u, hu, hu0⟩ := U.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hW
  -- One of the angles of `u` with `w` and with `-w` is at most `π / 2`.
  have h := minAngle_le_angle hu (W.neg_mem hw) hu0 (neg_ne_zero.2 hw0)
  rw [angle_neg_right] at h
  linarith [minAngle_le_angle hu hw hu0 hw0]

/-- The distance from `u ∈ U` to any vector of `W` is at least `‖u‖ sin θ`, where `θ` is the least
angle between `U` and `W`. -/
theorem sin_minAngle_mul_norm_le_norm_add {u w : E} (hu : u ∈ U) (hw : w ∈ W) :
    Real.sin (U.minAngle W) * ‖u‖ ≤ ‖u + w‖ := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  rcases eq_or_ne w 0 with rfl | hw0
  · simpa using mul_le_mul_of_nonneg_right (Real.sin_le_one (U.minAngle W)) (norm_nonneg u)
  have h₀ := minAngle_nonneg U W
  have h₁ := minAngle_le_angle hu hw hu0 hw0
  have h₂ := minAngle_le_angle hu (W.neg_mem hw) hu0 (neg_ne_zero.2 hw0)
  rw [angle_neg_right] at h₂
  have hsin : Real.sin (U.minAngle W) ≤ Real.sin (angle u w) := by
    rcases le_total (angle u w) (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h h₁
    · rw [← Real.sin_pi_sub (angle u w)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) h₂
  refine (mul_le_mul_of_nonneg_right hsin (norm_nonneg u)).trans (abs_le_of_sq_le_sq' ?_
    (norm_nonneg _)).2
  have h := norm_add_smul_sq u w 1
  rw [one_smul] at h
  rw [h, mul_comm]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **The norm of an oblique projection.** The continuous projection onto `U` along a topological
complement `W ≠ 0` has norm `1 / sin θ`, where `θ` is the least angle between `U` and `W`. For
`U = 0` both sides are `0`. -/
theorem norm_projectionL_eq_inv_sin_minAngle (h : IsTopCompl U W) (hW : W ≠ ⊥) :
    ‖U.projectionL W h‖ = (Real.sin (U.minAngle W))⁻¹ := by
  set P := U.projectionL W h
  rcases eq_or_ne U ⊥ with rfl | hU
  · have h0 : P = 0 := ContinuousLinearMap.ext fun v ↦ (mem_bot ℝ).1 (projectionL_apply_mem h v)
    simp [h0]
  -- The point of `u + ℝ w` nearest to the origin is projected to `u`.
  have hsin {u w : E} (hu : u ∈ U) (hw : w ∈ W) (hu0 : u ≠ 0) (hw0 : w ≠ 0) :
      1 ≤ ‖P‖ * Real.sin (angle u w) := by
    set c := -(‖u‖ * Real.cos (angle u w)) / ‖w‖
    have hv : ‖u + c • w‖ = ‖u‖ * Real.sin (angle u w) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (sin_angle_nonneg u w)),
        norm_add_smul_sq, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw0), neg_add_cancel,
        zero_pow two_ne_zero, add_zero]
    have hPv : P (u + c • w) = u := by
      rw [map_add, projectionL_apply_eq_zero_of_mem_right h (W.smul_mem c hw), add_zero]
      exact projectionL_apply_left h ⟨u, hu⟩
    have hle := P.le_opNorm (u + c • w)
    rw [hPv, hv, mul_left_comm] at hle
    exact (le_mul_iff_one_le_right (norm_pos_iff.2 hu0)).1 hle
  have hθ : 1 ≤ ‖P‖ * Real.sin (U.minAngle W) := by
    obtain ⟨u, hu, hu0⟩ := U.exists_mem_ne_zero_of_ne_bot hU
    obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hW
    have hcl : IsClosed {θ | 1 ≤ ‖P‖ * Real.sin θ} := isClosed_le (by fun_prop) (by fun_prop)
    refine hcl.closure_subset_iff.2 ?_ (csInf_mem_closure ⟨_, u, hu, w, hw, hu0, hw0, rfl⟩
      ⟨0, by rintro _ ⟨u, -, w, -, -, -, rfl⟩; exact angle_nonneg u w⟩)
    rintro _ ⟨u, hu, w, hw, hu0, hw0, rfl⟩
    exact hsin hu hw hu0 hw0
  have hpos : 0 < Real.sin (U.minAngle W) :=
    pos_of_mul_pos_right (one_pos.trans_le hθ) (norm_nonneg P)
  refine le_antisymm (P.opNorm_le_bound (inv_pos.2 hpos).le fun v ↦ ?_)
    ((inv_le_iff_one_le_mul₀ hpos).2 hθ)
  rw [le_inv_mul_iff₀ hpos]
  have hv : v - P v ∈ W := by
    rw [← projectionL_apply_eq_zero_iff h, map_sub, sub_eq_zero]
    exact (projectionL_apply_left h ⟨_, projectionL_apply_mem h v⟩).symm
  exact (sin_minAngle_mul_norm_le_norm_add (projectionL_apply_mem h v) hv).trans_eq
    (congrArg _ (add_sub_cancel _ v))

/-- For topologically complementary subspaces `U` and `W` with least angle `θ`, the projection `P`
onto `U` along `W` satisfies `log ‖P‖ = -log (sin θ)`. If `U` or `W` is zero, both sides are `0`. -/
theorem log_norm_projectionL (h : IsTopCompl U W) :
    Real.log ‖U.projectionL W h‖ = -Real.log (Real.sin (U.minAngle W)) := by
  rcases eq_or_ne W ⊥ with rfl | hW
  · obtain rfl : U = ⊤ := by simpa using h.isCompl.sup_eq_top
    have h1 : (⊤ : Submodule ℝ E).projectionL ⊥ h = ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.ext fun v ↦ projectionL_apply_left h ⟨v, mem_top⟩
    rw [h1, minAngle_bot_right, Real.sin_zero, Real.log_zero, neg_zero]
    cases subsingleton_or_nontrivial E
    · simp [Subsingleton.elim (ContinuousLinearMap.id ℝ E) 0]
    · simp
  · rw [norm_projectionL_eq_inv_sin_minAngle h hW, Real.log_inv]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The angle whose sine is the relative distance of `u` from `W` has as its cosine the relative
length of the projection of `u` onto `W`. -/
private theorem arcsin_norm_starProjection_orthogonal_div {u : E} (hu : u ≠ 0) :
    Real.arcsin (‖Wᗮ.starProjection u‖ / ‖u‖) = Real.arccos (‖W.starProjection u‖ / ‖u‖) := by
  rw [Real.arccos_eq_arcsin (by positivity),
    ← Real.sqrt_sq (by positivity : 0 ≤ ‖Wᗮ.starProjection u‖ / ‖u‖)]
  congr 2
  field_simp
  linarith [W.norm_sq_eq_add_norm_sq_starProjection u]

/-- **The least angle is the last principal angle.** For `W ≠ 0`, the least angle between nonzero
vectors of `U` and `W` is the smallest of the `dim U` principal angles from `U` to `W`. -/
theorem minAngle_eq_principalAngles (hW : W ≠ ⊥) :
    U.minAngle W = U.principalAngles W (finrank ℝ U - 1) := by
  rcases eq_or_ne U ⊥ with rfl | hU
  · rw [minAngle_bot_left, principalAngles_of_finrank_le _ _ (by simp)]
  have := nontrivial_iff_ne_bot.2 hU
  set S : U →ₗ[ℝ] E := (U.sinThetaEmbedding W).toLinearMap
  have hS (u : U) : ‖S u‖ = ‖Wᗮ.starProjection (u : E)‖ := by simp [S]
  rw [principalAngles_apply, ← singularValues_sinThetaEmbedding, ← LinearMap.minimalStretch_def,
    minAngle_def]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · -- A unit vector `u` of `U` closest to `W` and its projection onto `W` realise the angle.
    obtain ⟨u, hu, huS⟩ := S.exists_mem_sphere_norm_apply_eq_minimalStretch
    have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have hu0 : (u : E) ≠ 0 := norm_ne_zero_iff.1 (hu1 ▸ one_ne_zero)
    have harc := arcsin_norm_starProjection_orthogonal_div (W := W) hu0
    rw [hu1, div_one, div_one, ← hS, huS] at harc
    by_cases hP : W.starProjection (u : E) = 0
    · obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hW
      refine ⟨u, u.property, w, hw, hu0, hw0, ?_⟩
      rw [harc, angle, ← starProjection_eq_self_iff.2 hw, ← inner_starProjection_left_eq_right, hP]
      simp
    · refine ⟨u, u.property, _, W.starProjection_apply_mem u, hu0, hP, ?_⟩
      have hin : ⟪(u : E), W.starProjection u⟫ = ‖W.starProjection (u : E)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_starProjection_left_eq_right,
          starProjection_eq_self_iff.2 (W.starProjection_apply_mem _)]
      rw [harc, angle, hin, hu1, one_mul, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hP)]
  · rintro _ ⟨u, hu, w, hw, hu0, hw0, rfl⟩
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
    refine (Real.arcsin_le_arcsin ((le_div_iff₀ hu').2 ?_)).trans
      ((arcsin_norm_starProjection_orthogonal_div (W := W) hu0).trans_le (Real.arccos_le_arccos ?_))
    · simpa [hS] using S.minimalStretch_mul_norm_le_norm_apply ⟨u, hu⟩
    · rw [div_le_div_iff₀ (mul_pos hu' (norm_pos_iff.2 hw0)) hu',
        ← starProjection_eq_self_iff.2 hw, ← inner_starProjection_left_eq_right,
        starProjection_eq_self_iff.2 hw]
      nlinarith [real_inner_le_norm (W.starProjection u) w]

/-- For `W ≠ 0`, the sine of the least angle between `U` and `W` is the minimal stretch of the
orthogonal projection of `U` onto `Wᗮ`, that is, the least principal sine. -/
theorem sin_minAngle_eq_minimalStretch (hW : W ≠ ⊥) :
    Real.sin (U.minAngle W) = (U.sinThetaEmbedding W).toLinearMap.minimalStretch := by
  rw [minAngle_eq_principalAngles hW, sin_principalAngles, LinearMap.minimalStretch_def,
    singularValues_sinThetaEmbedding]

/-- The least angle between two nonzero subspaces is positive if and only if they are disjoint. -/
theorem minAngle_pos_iff (hU : U ≠ ⊥) (hW : W ≠ ⊥) : 0 < U.minAngle W ↔ Disjoint U W := by
  refine ⟨fun h ↦ disjoint_def.2 fun v hvU hvW ↦ by_contra fun hv ↦ ?_, fun h ↦ ?_⟩
  · exact (h.trans_le (minAngle_le_angle hvU hvW hv hv)).ne' (angle_self hv)
  · have := nontrivial_iff_ne_bot.2 hU
    refine (minAngle_nonneg U W).lt_of_ne' fun h0 ↦ ?_
    have hpos := (LinearMap.minimalStretch_pos_iff (U.sinThetaEmbedding W).toLinearMap).2
      ((injective_iff_map_eq_zero _).2 fun u hu ↦ ?_)
    · rw [← sin_minAngle_eq_minimalStretch hW, h0, Real.sin_zero] at hpos
      exact hpos.false
    · rw [ContinuousLinearMap.coe_coe, sinThetaEmbedding_apply, starProjection_apply_eq_zero_iff,
        orthogonal_orthogonal] at hu
      exact Subtype.ext (disjoint_def.1 h u u.property hu)

end FiniteDimensional

end Submodule
