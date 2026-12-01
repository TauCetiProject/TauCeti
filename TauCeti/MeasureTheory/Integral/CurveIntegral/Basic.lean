/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Basic properties of curve integrals

The derivative within the unit interval in `curveIntegralFun` agrees almost everywhere with
the ordinary derivative of `Path.extend`. Consequently curve integrability can be checked
using this ordinary derivative, just as the value of the curve integral can be computed with it.
The curve integral only depends on the values of the `1`-form on the range of the path
(`TauCeti.curveIntegral_congr`).

The integral of a `1`-form along the image of a path under a map is the integral of the pullback of
the form along the path (`TauCeti.curveIntegral_map`). The integral of an exact `1`-form `dg` along
a differentiable path is the difference of the values of `g` at its endpoints
(`TauCeti.curveIntegral_eq_sub_of_hasFDerivAt`).
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- Curve integrability is equivalent to interval integrability of the ordinary velocity
paired with the 1-form. The endpoint derivative values do not affect integrability. -/
theorem curveIntegrable_iff_intervalIntegrable_deriv {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p q : E}
    (ω : E → E →L[𝕜] F) (γ : Path p q) :
    CurveIntegrable ω γ ↔
      IntervalIntegrable (fun t ↦ ω (γ.extend t) (deriv γ.extend t)) volume 0 1 := by
  apply intervalIntegrable_congr_ae
  rw [Filter.EventuallyEq, uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [curveIntegralFun_def, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- The curve integral of a `1`-form along a path only depends on the values of the form on the
range of the path. -/
theorem curveIntegral_congr {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p q : E} {ω ω' : E → E →L[𝕜] F} {γ : Path p q}
    (h : EqOn ω ω' (range γ)) : ∫ᶜ x in γ, ω x = ∫ᶜ x in γ, ω' x := by
  have hfun : curveIntegralFun ω γ = curveIntegralFun ω' γ := by
    funext t
    rw [curveIntegralFun_def', curveIntegralFun_def', h (γ.extend_range ▸ mem_range_self t)]
  rw [curveIntegral_def', curveIntegral_def', hfun]

section Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q : E} {γ : Path p q}

/-- **Change of variables for curve integrals.** The integral of a `1`-form along the image of a
differentiable path `γ` under a map `f` is the integral along `γ` of the pullback of the form. -/
theorem curveIntegral_map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    {f' : E → E →L[ℝ] G} (hf : Continuous f) (hf' : ∀ z ∈ range γ, HasFDerivAt f (f' z) z)
    (hγ : DifferentiableOn ℝ γ.extend unitInterval) (ω : G → G →L[ℝ] F) :
    ∫ᶜ z in γ.map hf, ω z = ∫ᶜ z in γ, ω (f z) ∘L f' z := by
  have hext : (γ.map hf).extend = f ∘ γ.extend := by
    ext t
    simp [Path.extend, IccExtend]
  rw [curveIntegral_def, curveIntegral_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hd := (hf' (γ.extend t) (γ.extend_range ▸ mem_range_self t)).comp_hasDerivWithinAt t
    (hγ t ht).hasDerivWithinAt
  simp only [curveIntegralFun_def, hext, hd.derivWithin (uniqueDiffOn_Icc_zero_one t ht),
    Function.comp_apply, ContinuousLinearMap.comp_apply]

/-- **The fundamental theorem of calculus along a path.** If the curve-integrable `1`-form `ω` is
the derivative of `g` at every point of a differentiable path from `p` to `q`, then its integral
along the path is `g q - g p`. -/
theorem curveIntegral_eq_sub_of_hasFDerivAt [CompleteSpace F] {ω : E → E →L[ℝ] F} {g : E → F}
    (hg : ∀ z ∈ range γ, HasFDerivAt g (ω z) z) (hγ : DifferentiableOn ℝ γ.extend unitInterval)
    (hω : CurveIntegrable ω γ) : ∫ᶜ z in γ, ω z = g q - g p := by
  have hd (t : ℝ) (ht : t ∈ unitInterval) : HasDerivWithinAt (g ∘ γ.extend)
      (curveIntegralFun ω γ t) unitInterval t := by
    rw [curveIntegralFun_def]
    exact (hg _ (γ.extend_range ▸ mem_range_self t)).comp_hasDerivWithinAt t
      (hγ t ht).hasDerivWithinAt
  rw [curveIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hω]
  simp

end Real

end TauCeti
