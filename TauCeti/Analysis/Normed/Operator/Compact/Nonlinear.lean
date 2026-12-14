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

* `TauCeti.isCompactMap_const`, `TauCeti.IsCompactMap.add`, `TauCeti.IsCompactMap.neg`,
  `TauCeti.IsCompactMap.sub`, `TauCeti.IsCompactMap.comp_add_left`,
  `TauCeti.IsCompactMap.clm_comp`, `Continuous.comp_isCompactMap`: compact maps are stable under
  constants, sums, negation, differences, translation of the argument and composition on the left
  with continuous maps.
* `ContinuousLinearMap.isCompactMap_iff_isCompactOperator`: a continuous linear map is a compact
  map exactly when it is a compact operator (one direction is `IsCompactOperator.isCompactMap`).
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

section Operations

variable {X Y Z : Type*} [TopologicalSpace X] [Bornology X] [TopologicalSpace Y]
  [TopologicalSpace Z] {f : X → Y} {g : X → Z}

/-- A constant map is a compact map. -/
theorem isCompactMap_const [R1Space Y] (c : Y) : IsCompactMap fun _ : X ↦ c :=
  ⟨continuous_const, fun _ _ ↦ isCompact_singleton.closure_of_subset
    (image_subset_iff.2 fun _ _ ↦ rfl)⟩

/-- The pairing of two compact maps is a compact map. -/
theorem IsCompactMap.prodMk (hf : IsCompactMap f) (hg : IsCompactMap g) :
    IsCompactMap fun x ↦ (f x, g x) := by
  refine ⟨hf.continuous.prodMk hg.continuous, fun s hs ↦ ?_⟩
  have hC := (hf.isCompact_closure_image hs).prod (hg.isCompact_closure_image hs)
  refine hC.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isClosed_closure.prod isClosed_closure))
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨subset_closure (mem_image_of_mem f hx), subset_closure (mem_image_of_mem g hx)⟩

/-- A continuous map composed after a compact map is a compact map. -/
theorem _root_.Continuous.comp_isCompactMap [R1Space Z] {h : Y → Z} (hh : Continuous h)
    (hf : IsCompactMap f) : IsCompactMap (h ∘ f) := by
  refine ⟨hh.comp hf.continuous, fun s hs ↦ ?_⟩
  refine ((hf.isCompact_closure_image hs).image hh).closure_of_subset ?_
  rw [image_comp]
  exact image_mono subset_closure

/-- The negation of a compact map is a compact map. -/
theorem IsCompactMap.neg [R1Space Y] [Neg Y] [ContinuousNeg Y] (hf : IsCompactMap f) :
    IsCompactMap fun x ↦ -f x :=
  continuous_neg.comp_isCompactMap hf

/-- The sum of two compact maps is a compact map. -/
theorem IsCompactMap.add [R1Space Y] [Add Y] [ContinuousAdd Y] {f₁ f₂ : X → Y}
    (hf₁ : IsCompactMap f₁) (hf₂ : IsCompactMap f₂) : IsCompactMap fun x ↦ f₁ x + f₂ x :=
  continuous_add.comp_isCompactMap (hf₁.prodMk hf₂)

/-- The difference of two compact maps is a compact map. -/
theorem IsCompactMap.sub [R1Space Y] [Sub Y] [ContinuousSub Y] {f₁ f₂ : X → Y}
    (hf₁ : IsCompactMap f₁) (hf₂ : IsCompactMap f₂) : IsCompactMap fun x ↦ f₁ x - f₂ x :=
  continuous_sub.comp_isCompactMap (hf₁.prodMk hf₂)

end Operations

/-- A compact map precomposed with a translation of a seminormed group is a compact map. -/
theorem IsCompactMap.comp_add_left {X Y : Type*} [SeminormedAddCommGroup X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsCompactMap f) (ω : X) : IsCompactMap fun v ↦ f (ω + v) := by
  refine ⟨hf.continuous.comp (continuous_const_add ω), fun s hs ↦ ?_⟩
  obtain ⟨r, hr⟩ := hs.subset_closedBall 0
  refine (hf.isCompact_closure_image (isBounded_closedBall (x := ω) (r := r))).of_isClosed_subset
    isClosed_closure (closure_mono ?_)
  rintro _ ⟨v, hv, rfl⟩
  exact mem_image_of_mem f (add_mem_closedBall_iff_norm.2 (mem_closedBall_zero_iff.1 (hr hv)))

end TauCeti

section Derivative

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A compact continuous linear operator between normed spaces is a compact map. -/
theorem IsCompactOperator.isCompactMap {f : E →L[𝕜] F} (hf : IsCompactOperator f) :
    TauCeti.IsCompactMap f :=
  ⟨f.continuous, fun _ hs ↦ hf.isCompact_closure_image_of_bounded hs⟩

/-- A continuous linear map between normed spaces is a compact map exactly when it is a compact
operator. -/
theorem ContinuousLinearMap.isCompactMap_iff_isCompactOperator (f : E →L[𝕜] F) :
    TauCeti.IsCompactMap f ↔ IsCompactOperator f :=
  ⟨fun h ↦ (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2
      ⟨ball 0 1, ball_mem_nhds 0 one_pos, _, h.isCompact_closure_image isBounded_ball,
        subset_closure⟩,
    IsCompactOperator.isCompactMap⟩

/-- A compact map followed by a continuous linear map is a compact map. -/
theorem TauCeti.IsCompactMap.clm_comp {X : Type*} [TopologicalSpace X] [Bornology X] {f : X → E}
    (hf : TauCeti.IsCompactMap f) (A : E →L[𝕜] F) : TauCeti.IsCompactMap fun x ↦ A (f x) :=
  A.continuous.comp_isCompactMap hf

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
    rw [add_mem_ball_iff_norm, norm_smul]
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
