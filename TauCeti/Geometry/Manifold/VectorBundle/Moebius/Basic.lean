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
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.LocalFrame

/-!
# The smooth Möbius line bundle

The locally constant transitions of `moebiusCore` define a smooth vector bundle
(`instIsContMDiffMoebiusCore`). The chart angles from the topological bundle API are smooth
on their chart domains (`contMDiffAt_moebiusAngle`), and the fibre metric is `Cⁿ` for every `n`
(`instIsContMDiffRiemannianBundleMoebiusCore`). The local frame of a chart, for the basis `1` of
the model fibre `ℝ`, is its unit section `moebiusUnitSection`
(`localFrame_moebiusCore_localTriv_singleton`).
-/

public noncomputable section

open Bundle Filter Manifold Real Set
open scoped ContDiff Manifold Real Topology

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

/-- The local frame of the standard trivialization `i`, for the basis `1` of the model fibre `ℝ`,
is the unit section of chart `i`. Both are zero off the chart. -/
@[simp]
theorem localFrame_moebiusCore_localTriv_singleton (i : Bool) (k : Unit) :
    (moebiusCore.localTriv i).localFrame (Module.Basis.singleton Unit ℝ) k =
      moebiusUnitSection i := by
  funext z
  rw [← Manifold.symmL_basis_eq_localFrame, Module.Basis.singleton_apply, moebiusUnitSection_apply]

/-- The fibre metric of the Möbius line is `Cⁿ` for every `n`, in particular analytic. -/
instance instIsContMDiffRiemannianBundleMoebiusCore (n : ℕ∞ω) :
    IsContMDiffRiemannianBundle (𝓡 1) n ℝ moebiusCore.Fiber := by
  refine isContMDiffRiemannianBundle_of_contMDiffOn_inner_localFrame
    (Module.Basis.singleton Unit ℝ) fun x i j ↦
      (contMDiffOn_const (c := (1 : ℝ))).congr fun z hz ↦ ?_
  have he : trivializationAt ℝ moebiusCore.Fiber x =
      moebiusCore.localTriv (moebiusCore.indexAt x) :=
    (moebiusCore.trivializationAt x).trans (moebiusCore.localTrivAt_def x).symm
  have hz' : z ∈ moebiusBaseSet (moebiusCore.indexAt x) := by
    rwa [he, moebiusCore_localTriv_baseSet] at hz
  simp only [he, localFrame_moebiusCore_localTriv_singleton]
  rw [real_inner_self_eq_norm_sq, norm_moebiusUnitSection _ hz', one_pow]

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
