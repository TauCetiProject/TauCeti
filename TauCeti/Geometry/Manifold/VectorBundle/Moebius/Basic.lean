/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Moebius
public import TauCeti.Topology.VectorBundle.Coordinates
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.LocalFrame

/-!
# The smooth Möbius line bundle

The locally constant transitions of `moebiusCore` define a smooth vector bundle
(`instIsContMDiffMoebiusCore`). The chart angles from the topological bundle API are smooth
on their chart domains (`contMDiffAt_moebiusAngle`).
-/

public noncomputable section

open Bundle Filter Manifold Real Set
open scoped ContDiff Manifold Real InnerProductSpace RealInnerProductSpace Topology

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

private theorem eventuallyEq_moebiusCoordChange (i j : Bool) {z : Circle}
    (hz : z ∈ moebiusCore.baseSet i ∩ moebiusCore.baseSet j) :
    moebiusCore.coordChange i j =ᶠ[𝓝 z] fun _ ↦ moebiusCore.coordChange i j z := by
  by_cases h : i = j
  · exact Eventually.of_forall (fun _ ↦ by simp [h])
  have hz' := im_ne_zero_of_mem_moebiusBaseSet h
    (by simpa only [moebiusCore_baseSet] using hz.1)
    (by simpa only [moebiusCore_baseSet] using hz.2)
  have him : Continuous (fun w : Circle ↦ (w : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtypeVal
  rcases hz'.lt_or_gt with hn | hp
  · filter_upwards [him.continuousAt.eventually (gt_mem_nhds hn)] with w hw
    simp [h, moebiusSign_of_neg hw, moebiusSign_of_neg hn]
  · filter_upwards [him.continuousAt.eventually (lt_mem_nhds hp)] with w hw
    simp [h, moebiusSign_of_pos hw, moebiusSign_of_pos hp]

/-- The locally constant Möbius transitions define a smooth vector bundle. -/
instance instIsContMDiffMoebiusCore (n : ℕ∞ω) : moebiusCore.IsContMDiff (𝓡 1) n where
  contMDiffOn_coordChange i j _ hz :=
    (contMDiffAt_const.congr_of_eventuallyEq
      (eventuallyEq_moebiusCoordChange i j hz)).contMDiffWithinAt

/-- The fibre metric of the Möbius line is analytic. The singleton local frame has constant
Gram matrix because `moebiusLocalTriv_inner` identifies it with the unit frame of `ℝ`. -/
instance instIsContMDiffRiemannianBundleMoebiusCore (n : ℕ∞ω) :
    IsContMDiffRiemannianBundle (𝓡 1) n ℝ moebiusCore.Fiber := by
  classical
  refine isContMDiffRiemannianBundle_of_contMDiffOn_inner_localFrame
    (Module.Basis.singleton Unit ℝ) fun x i j ↦ ?_
  cases i
  cases j
  refine contMDiffOn_const (c := (1 : ℝ)) |>.congr fun z hz ↦ ?_
  let e := trivializationAt ℝ moebiusCore.Fiber x
  have he : e = moebiusCore.localTriv (moebiusCore.indexAt x) := moebiusCore.trivializationAt x
  have hz' : z ∈ (moebiusCore.localTriv (moebiusCore.indexAt x)).baseSet := he ▸ hz
  have h := moebiusLocalTriv_inner (moebiusCore.indexAt x) hz'
    (e.localFrame (Module.Basis.singleton Unit ℝ) () z)
    (e.localFrame (Module.Basis.singleton Unit ℝ) () z)
  rw [← he, e.localFrame_apply_of_mem_baseSet _ hz, Manifold.basisAt_apply, e.symmL_apply hz,
    e.apply_mk_symm hz] at h
  change ⟪e.localFrame (Module.Basis.singleton Unit ℝ) () z,
    e.localFrame (Module.Basis.singleton Unit ℝ) () z⟫_ℝ = 1
  rw [e.localFrame_apply_of_mem_baseSet _ hz, Manifold.basisAt_apply, e.symmL_apply hz]
  simpa only [real_inner_self_eq_norm_sq, Module.Basis.singleton_apply, norm_one, one_pow]
    using h.symm

/-- The selected angle is Cⁿ at every point of its chart domain. -/
theorem contMDiffAt_moebiusAngle (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i)
    (n : ℕ∞ω) : ContMDiffAt (𝓡 1) 𝓘(ℝ) n (moebiusAngle i) z := by
  cases i
  · have hslit : -(z : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra! h
      rcases (Circle.im_coe_eq_zero_iff z).1 (by simpa using h.2) with rfl | rfl
      · exact mem_moebiusBaseSet.1 hz (by simp)
      · norm_num at h
    rw [funext moebiusAngle_false]
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) n (fun w : Circle ↦ (w : ℂ)) :=
      contMDiff_coe_sphere
    exact ((Complex.contDiffAt_arg hslit).contMDiffAt.comp z hcoe.neg.contMDiffAt).add
      contMDiffAt_const
  · have hslit : (z : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra! h
      rcases (Circle.im_coe_eq_zero_iff z).1 h.2 with rfl | rfl
      · norm_num at h
      · exact mem_moebiusBaseSet.1 hz (by simp)
    rw [funext moebiusAngle_true]
    exact contMDiffAt_circle_arg (Complex.abs_arg_lt_pi_of_mem_slitPlane hslit)

end TauCeti
