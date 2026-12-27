/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Topology.LocallyConstant.Preconnected

/-!
# Differentiable functions with zero derivative on a connected open set

Let `f` be a differentiable function on a connected open set of a topological vector space over
`ℝ` or `ℂ`, with values in a space whose points are separated by continuous linear functionals.
The derivative of `f` vanishes at every point of the set exactly when `f` is constant there
(`IsOpen.forall_fderiv_eq_zero_iff_exists_eq_const`). Along the segment from a point to a nearby
one, each continuous linear functional of `f` is a function of one scalar variable with zero
derivative, so the mean value inequality makes `f` locally constant.
-/

public section

/-- Let `f` be a function from a real or complex topological vector space to a space whose points
are separated by its continuous linear functionals, such as a normed space, and let `f` be
differentiable over that scalar field on a connected open set `s` (possibly empty). Then the
derivative of `f` is zero at every point of `s` exactly when `f` is constant on `s`. -/
theorem IsOpen.forall_fderiv_eq_zero_iff_exists_eq_const {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [AddCommGroup F]
    [Module 𝕜 F] [TopologicalSpace F] [SeparatingDual 𝕜 F] {f : E → F} {s : Set E}
    (hs : IsOpen s) (hc : IsPreconnected s) (hf : DifferentiableOn 𝕜 f s) :
    (∀ x ∈ s, fderiv 𝕜 f x = 0) ↔ ∃ c, ∀ x ∈ s, f x = c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, h⟩ _ hx ↦ TauCeti.fderiv_eq_zero_of_eqOn_const 𝕜 hs (c := c) h hx⟩
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  suffices hloc : ∀ x ∈ s, ∀ᶠ y in nhdsWithin x s, f y = f x by
    obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
    · exact ⟨f 0, by simp⟩
    · exact ⟨f a, fun x hx ↦ hc.apply_eq_of_eventually_eq hloc hx ha⟩
  intro x hx
  -- For `v` in a balanced neighbourhood of `0`, the set `s` contains `x + z • v` if `‖z‖ ≤ 1`.
  have hU : (x + ·) ⁻¹' s ∈ nhds (0 : E) :=
    (continuous_const_add x).continuousAt.preimage_mem_nhds (by simpa using hs.mem_nhds hx)
  have hV : (· - x) ⁻¹' balancedCore 𝕜 ((x + ·) ⁻¹' s) ∈ nhds x :=
    (continuous_sub_right x).continuousAt.preimage_mem_nhds
      (by simpa using balancedCore_mem_nhds_zero hU)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hV] with y hy
  -- So `z ↦ φ (f (x + z • (y - x)))` has derivative `0` on the unit ball, for each functional `φ`.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ ↦ ?_
  have hd : ∀ z ∈ Metric.closedBall (0 : 𝕜) 1, HasFDerivWithinAt
      (fun z : 𝕜 ↦ φ (f (x + z • (y - x)))) (0 : 𝕜 →L[𝕜] 𝕜) (Metric.closedBall 0 1) z := by
    intro z hz
    have hz' : x + z • (y - x) ∈ s := balancedCore_subset ((x + ·) ⁻¹' s)
      ((balancedCore.balanced _).smul_mem (by simpa using hz) hy)
    have h0 := (hf.differentiableAt (hs.mem_nhds hz')).hasFDerivAt
    rw [h _ hz'] at h0
    simpa [Function.comp_def] using (φ.comp_hasFDerivAt (HasFDerivAt.comp_continuousLinearMap
      (.toSpanSingleton 𝕜 (y - x)) z ((hasFDerivAt_comp_add_left x).mpr h0))).hasFDerivWithinAt
  have hle := (convex_closedBall (0 : 𝕜) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (C := 0) (by simp) (x := 0) (y := 1) (by simp) (by simp)
  simpa [sub_eq_zero] using hle
