/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact nonlinear maps

A map `f : X → Y` is *compact* (`TauCeti.IsCompactMap`) if it is continuous and sends bounded
sets to sets with compact closure. This is the compactness of the nonlinear maps of the
Leray–Schauder theory, and of the nonlinear part `N` of an equation `L₀ u + N u = 0` with `L₀`
invertible, as in the compact case of Plum's existence theorem. Mathlib's `IsCompactOperator` is
stated for arbitrary maps but only asks that one neighbourhood of `0` has an image with compact
closure; for a nonlinear map this says nothing about other bounded sets. For continuous linear
maps between normed spaces the two notions agree
(`ContinuousLinearMap.isCompactMap_iff_isCompactOperator`).

The derivative of a compact map into a Banach space is a compact operator. More precisely, if
`N` has derivative `N'` at `x` and maps a neighbourhood of `x` into a compact set, then `N'` is a
compact operator (`HasFDerivAt.isCompactOperator`): for every `ε > 0` and a small enough scalar
`c ≠ 0`, the image of the unit ball under `N'` lies within `ε` of the compact set of difference
quotients `c⁻¹ (N (x + c v) - N x)`, so it is totally bounded.

## Main definitions

* `TauCeti.IsCompactMap`: continuous maps sending bounded sets to sets with compact closure.

## Main results

* `ContinuousLinearMap.isCompactMap_iff_isCompactOperator`: a continuous linear map is a compact
  map exactly when it is a compact operator.
* `HasFDerivAt.isCompactOperator`: the derivative of a map sending a neighbourhood of a point
  into a compact set is a compact operator.
* `TauCeti.IsCompactMap.isCompactOperator_fderiv`: the derivative of a compact map into a Banach
  space is a compact operator at every point.

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer, 2019, Definition 12.3, p. 425, and the
  compactness of `N'(ω)`, p. 182.
-/

public section

open Bornology Filter Metric Set Topology

namespace TauCeti

/-- A map `f : X → Y` is *compact* if it is continuous and the image of every bounded set has
compact closure. -/
structure IsCompactMap {X Y : Type*} [TopologicalSpace X] [Bornology X] [TopologicalSpace Y]
    (f : X → Y) : Prop where
  /-- A compact map is continuous. -/
  continuous : Continuous f
  /-- A compact map sends bounded sets to sets with compact closure. -/
  isCompact_closure_image ⦃s : Set X⦄ : IsBounded s → IsCompact (closure (f '' s))

theorem isCompactMap_iff {X Y : Type*} [TopologicalSpace X] [Bornology X] [TopologicalSpace Y]
    {f : X → Y} :
    IsCompactMap f ↔ Continuous f ∧ ∀ s : Set X, IsBounded s → IsCompact (closure (f '' s)) :=
  ⟨fun h ↦ ⟨h.continuous, fun _ hs ↦ h.isCompact_closure_image hs⟩, fun h ↦ ⟨h.1, h.2⟩⟩

end TauCeti

section Derivative

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear map between normed spaces is a compact map exactly when it is a compact
operator. -/
theorem ContinuousLinearMap.isCompactMap_iff_isCompactOperator (f : E →L[𝕜] F) :
    TauCeti.IsCompactMap f ↔ IsCompactOperator f :=
  ⟨fun h ↦ (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2
      ⟨ball 0 1, ball_mem_nhds 0 one_pos, _, h.isCompact_closure_image isBounded_ball,
        subset_closure⟩,
    fun h ↦ ⟨f.continuous, fun _ hs ↦ h.isCompact_closure_image_of_bounded hs⟩⟩

/-- **Derivatives of maps that are compact near a point.** If `N` has derivative `N'` at `x` and
maps a neighbourhood of `x` into a compact subset of a Banach space, then `N'` is a compact
operator. -/
theorem HasFDerivAt.isCompactOperator [CompleteSpace F] {N : E → F} {N' : E →L[𝕜] F} {x : E}
    (hN : HasFDerivAt N N' x) (hK : ∃ K, IsCompact K ∧ N ⁻¹' K ∈ 𝓝 x) :
    IsCompactOperator N' := by
  obtain ⟨K, hK, hKx⟩ := hK
  obtain ⟨r₀, hr₀, hr₀K⟩ := Metric.mem_nhds_iff.1 hKx
  -- The image of the closed unit ball is totally bounded.
  refine (isCompactOperator_iff_totallyBounded_image_closedBall (N' : E →ₗ[𝕜] F) one_pos).2 ?_
  refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
  obtain ⟨r₁, hr₁, hrem⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hN.isLittleO.bound (half_pos hε))
  -- Rescale the unit ball by a scalar `c` into the ball where both bounds hold.
  obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt 𝕜 (lt_min hr₀ hr₁)
  have hc0' : c ≠ 0 := norm_pos_iff.1 hc0
  have hS : IsCompact ((fun z ↦ c⁻¹ • (z - N x)) '' K) := hK.image (by fun_prop)
  obtain ⟨t, htf, hSt⟩ := Metric.totallyBounded_iff.1 hS.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, htf, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
  have hy : x + c • v ∈ ball x (min r₀ r₁) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_right hc0.le hv1).trans_lt hc
  obtain ⟨y, hyt, hy'⟩ := mem_iUnion₂.1 (hSt ⟨_, hr₀K (ball_subset_ball (min_le_left _ _) hy),
    rfl⟩)
  refine mem_iUnion₂.2 ⟨y, hyt, ?_⟩
  have hb := hrem _ (ball_subset_ball (min_le_right _ _) hy)
  rw [add_sub_cancel_left] at hb
  -- `N' v` is within `ε / 2` of the difference quotient, which is within `ε / 2` of `y`.
  have hq : dist (N' v) (c⁻¹ • (N (x + c • v) - N x)) ≤ ε / 2 := by
    have hNv : N' v = c⁻¹ • N' (c • v) := by
      rw [map_smul, smul_smul, inv_mul_cancel₀ hc0', one_smul]
    rw [hNv, dist_eq_norm, ← smul_sub, norm_smul, norm_inv, norm_sub_rev]
    calc _ ≤ ‖c‖⁻¹ * (ε / 2 * ‖c • v‖) := by gcongr
      _ = ε / 2 * ‖v‖ := by rw [norm_smul]; field_simp
      _ ≤ ε / 2 := mul_le_of_le_one_right (half_pos hε).le hv1
  exact mem_ball.2 ((dist_triangle (N' v) (c⁻¹ • (N (x + c • v) - N x)) y).trans_lt
    (by linarith [mem_ball.1 hy']))

/-- **The derivative of a compact map is a compact operator.** At every point, the derivative of
a compact map into a Banach space is a compact operator; where the map is not differentiable the
derivative is `0`. -/
theorem TauCeti.IsCompactMap.isCompactOperator_fderiv [CompleteSpace F] {N : E → F}
    (hN : TauCeti.IsCompactMap N) (x : E) : IsCompactOperator (fderiv 𝕜 N x) := by
  by_cases hd : DifferentiableAt 𝕜 N x
  · exact hd.hasFDerivAt.isCompactOperator ⟨_, hN.isCompact_closure_image isBounded_ball,
      mem_of_superset (ball_mem_nhds x one_pos)
        fun _ hz ↦ subset_closure (mem_image_of_mem N hz)⟩
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact isCompactOperator_zero

end Derivative
