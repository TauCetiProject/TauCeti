/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Homogeneous
public import TauCeti.Geometry.Symplectic.Liouville.LinearAtInfinity

/-!
# Boundary profiles of homogeneous functions

On a Liouville completion, the radial coordinate along a trajectory starting on the boundary
is exponential in time. Hence all such trajectories leave any fixed compact set uniformly.
For a function homogeneous at infinity we can therefore read off a continuous profile on the
whole boundary from a single sufficiently late time slice. In degree one this is the slope
in the radial coordinate, which can vary from one boundary point to another.
-/

public section

open Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti.IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {Z : (x : M) → TangentSpace I x}

/-- A property holding outside a compact set eventually holds along the outgoing flow,
uniformly over the boundary of the Liouville domain. -/
theorem eventually_forall_frontier_flowOf (h : IsLiouvilleCompletion σ α W)
    (hZ : RoughForm.interior Z σ.val = α.val) {P : M → Prop} (hP : ∀ᶠ x in cocompact M, P x) :
    ∀ᶠ t in atTop, ∀ y ∈ frontier W, P (flowOf Z t y) := by
  obtain ⟨K, hK, hKP⟩ := hasBasis_cocompact.eventually_iff.1 hP
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · exact Eventually.of_forall fun _ _ _ ↦ hKP (by simp)
  have := h.finiteDimensional x
  obtain ⟨R, hR⟩ := hK.bddAbove_image (h.continuous_liouvilleRadialCoordinate hZ).continuousOn
  filter_upwards [eventually_ge_atTop 0, Real.tendsto_exp_atTop.eventually (eventually_gt_atTop R)]
    with t ht htR
  intro y hy
  apply hKP
  intro hk
  rw [← h.liouvilleRadialCoordinate_flowOf hZ hy ht] at htR
  exact htR.not_ge (hR (mem_image_of_mem _ hk))

/-- A function of degree `d` at infinity that is differentiable there has a unique continuous
boundary profile. The same threshold time works for every point of the boundary. -/
theorem existsUnique_boundaryProfile (h : IsLiouvilleCompletion σ α W)
    (hZ : RoughForm.interior Z σ.val = α.val) {F : M → ℝ} {d : ℝ}
    (hd : IsHomogeneousAtInfinity Z d F) (hF : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    ∃! f : C(↥(frontier W), ℝ), ∀ᶠ t in atTop, ∀ y : ↥(frontier W),
      F (flowOf Z t y) = Real.exp (d * t) * f y := by
  obtain ⟨K, hK, hscale⟩ := hd.exists_isCompact_apply_flowOf_eq (h.isCompleteVectorField hZ)
    ((h.contMDiff_of_interior_eq hZ).of_le (by simp)) hF
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (h.eventually_forall_frontier_flowOf hZ
      ((eventually_mem_set.mpr hK.compl_mem_cocompact).and hF))
  have hc : Continuous (fun y : ↥(frontier W) ↦ F (flowOf Z T y)) := by
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    have := h.finiteDimensional y
    have hψ : Continuous (flowOf Z T) := by
      rw [h.flowOf_eq_globalFlowDiffeomorph hZ]
      exact Diffeomorph.continuous _
    exact ((hT T le_rfl y y.property).2.continuousAt.comp hψ.continuousAt).comp
      continuous_subtypeVal.continuousAt
  let f : C(↥(frontier W), ℝ) :=
    ⟨fun y ↦ Real.exp (-(d * T)) * F (flowOf Z T y), continuous_const.mul hc⟩
  have hf : ∀ᶠ t in atTop, ∀ y : ↥(frontier W), F (flowOf Z t y) = Real.exp (d * t) * f y := by
    filter_upwards [eventually_ge_atTop T] with t ht
    intro y
    have hs := hscale (flowOf Z T y) (t - T) fun s hs ↦ by
      rw [uIcc_of_le (sub_nonneg.mpr ht)] at hs
      rw [h.flowOf_flowOf hZ]
      exact (hT _ (le_add_of_nonneg_left hs.1) y y.property).1
    rw [h.flowOf_flowOf hZ, sub_add_cancel, mul_sub, sub_eq_add_neg, Real.exp_add, mul_assoc] at hs
    exact hs
  refine ⟨f, hf, fun g hg ↦ ?_⟩
  obtain ⟨t, ht, ht'⟩ := (hf.and hg).exists
  ext y
  exact mul_left_cancel₀ (Real.exp_ne_zero _) ((ht' y).symm.trans (ht y))

end TauCeti.IsLiouvilleCompletion
