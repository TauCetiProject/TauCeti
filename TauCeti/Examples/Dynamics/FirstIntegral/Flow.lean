/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.FirstIntegral.ContMDiff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# First integrals of a rotation and of a translation flow

Checks for `TauCeti.IsFirstIntegral` and `TauCeti.IsRegularFirstIntegral`.

* For the rotation flow `φ_t(z) = exp(it) z` of `ℂ`, the function `‖z‖²` is a first integral,
  regular on `ℂ ∖ {0}`. The function `Re z` is not a first integral.
* For the translation flow `φ_t(x, y) = (x + t, y)` of `ℝ²` and the open set `U = {|x| > 1}`, which
  is not invariant, the function `sign x` is smooth on `U` with zero differential there, but it is
  not a first integral on `U`. On the invariant open set `{|y| > 1}` the function `sign y` is a
  first integral.
-/

public section

open Complex Filter Set TauCeti Topology
open scoped ContDiff Manifold

namespace TauCeti.Examples.FirstIntegral

/-- The rotation flow of the complex plane. -/
noncomputable def rotation (t : ℝ) (z : ℂ) : ℂ :=
  exp (t * I) * z

/-- `‖z‖²` is a first integral of the rotation flow, regular away from the origin. -/
example : IsRegularFirstIntegral 𝓘(ℝ, ℂ) 𝓘(ℝ) (flowRel (fun _ ↦ univ) rotation) univ {0}ᶜ
    fun z ↦ ‖z‖ ^ 2 where
  isFirstIntegral := isFirstIntegral_flowRel_iff.2 fun t z _ _ ↦ by
    simp [rotation, norm_exp_ofReal_mul_I]
  contMDiffOn := (contDiff_norm_sq ℝ).contMDiff.contMDiffOn
  subset := subset_univ _
  isRegularPoint z hz := by
    have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [isRegularPoint_iff_surjective_fderiv, (hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]
    refine fun w ↦ ⟨(w / (2 * ‖z‖ ^ 2)) • z, ?_⟩
    simp only [smul_apply, innerSL_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq,
      nsmul_eq_mul, Nat.cast_ofNat]
    field_simp

/-- `Re z` is not a first integral of the rotation flow: the rotation by `π / 2` maps `1` to
`i`. -/
example : ¬ IsFirstIntegral (flowRel (fun _ ↦ univ) rotation) univ re := fun h ↦ by
  have h1 := isFirstIntegral_flowRel_iff.1 h (Real.pi / 2) 1 ⟨mem_univ _, mem_univ _⟩ (mem_univ _)
  simp [rotation] at h1

/-- The flow `φ_t(x, y) = (x + t, y)` of the plane. -/
def translation (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t, p.2)

/-- On `{|x| > 1}` the function `sign x` is locally constant. -/
theorem eventually_sign_fst_eq {p : ℝ × ℝ} (hp : 1 < |p.1|) :
    (fun q : ℝ × ℝ ↦ Real.sign q.1) =ᶠ[𝓝 p] fun _ ↦ Real.sign p.1 := by
  rcases lt_abs.1 hp with h | h
  · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (zero_lt_one.trans h))]
      with q hq
    rw [Real.sign_of_pos hq, Real.sign_of_pos (zero_lt_one.trans h)]
  · have h' : p.1 < 0 := by linarith
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h')] with q hq
    rw [Real.sign_of_neg hq, Real.sign_of_neg h']

/-- On the open set `{|x| > 1}`, which is not invariant under the translation flow, `sign x` is
smooth with zero differential, but not a first integral. -/
example : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sign p.1) {p | 1 < |p.1|} ∧
    (∀ p ∈ {p : ℝ × ℝ | 1 < |p.1|}, fderiv ℝ (fun p : ℝ × ℝ ↦ Real.sign p.1) p = 0) ∧
    ¬ IsFirstIntegral (flowRel (fun _ ↦ univ) translation) {p | 1 < |p.1|}
      fun p ↦ Real.sign p.1 := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun h ↦ ?_⟩
  · exact (contDiffAt_const.congr_of_eventuallyEq (eventually_sign_fst_eq hp)).contDiffWithinAt
  · rw [(eventually_sign_fst_eq hp).fderiv_eq]
    simp
  · have h1 := isFirstIntegral_flowRel_iff.1 h 4 (-2, 0)
      ⟨by norm_num, mem_univ _⟩ (by norm_num [translation])
    norm_num [translation, Real.sign] at h1

/-- On the invariant open set `{|y| > 1}`, `sign y` is a first integral of the translation flow. -/
example : IsFirstIntegral (flowRel (fun _ ↦ univ) translation) {p | 1 < |p.2|}
    fun p ↦ Real.sign p.2 :=
  isFirstIntegral_flowRel_iff.2 fun _ _ _ _ ↦ by simp [translation]

end TauCeti.Examples.FirstIntegral
