/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Analyticity and derivatives of functions of the principal square root

The principal square root of an analytic function is analytic where the function avoids the branch
cut `(-∞, 0]`.

For the principal square root `√z` and a function `h` that is continuously differentiable at `0`,
the function `h(√z)` can have an algebraic branch point at `0`. Its derivative is `O(|z|^{-1/2})`
as `z → 0` in the slit plane.

## Main results

* `AnalyticAt.csqrt`: `√f` is analytic at `x` if `f` is and `f x` lies in the slit plane.
* `ContDiffAt.isBigO_deriv_comp_sqrt`: the derivative of `h(√z)` is `O(|z|^{-1/2})` as `z → 0` in
  the slit plane.

The estimate generalizes `AnalyticAt.isBigO_deriv_sub_div_cpow_half` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMFMathlib/Analysis/Complex/BoundarySquareRoot.lean`.
-/

public section

/-- The principal square root of an analytic function is analytic where the function takes values in
the slit plane. -/
theorem AnalyticAt.csqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E}
    (hf : AnalyticAt ℂ f x) (hx : f x ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun x ↦ Complex.sqrt (f x)) x :=
  hf.cpow analyticAt_const hx

open Asymptotics Filter
open scoped Topology

/-- If `h` is continuously differentiable at `0`, then the derivative of `h(√z)`, for the principal
square root, is `O(|z|^{-1/2})` as `z → 0` in the slit plane. -/
theorem ContDiffAt.isBigO_deriv_comp_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h : ℂ → E} (hh : ContDiffAt ℂ 1 h 0) :
    deriv (fun z ↦ h (Complex.sqrt z)) =O[𝓝[Complex.slitPlane] 0]
      fun z ↦ ‖z‖ ^ (-1 / 2 : ℝ) := by
  have hs : Tendsto Complex.sqrt (𝓝[Complex.slitPlane] 0) (𝓝 0) := by
    simpa using (Complex.continuousAt_sqrt (z := 0) (by simp)).tendsto.mono_left nhdsWithin_le_nhds
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ h z :=
    hh.eventually_differentiableAt le_rfl
  have hO : (fun z ↦ deriv h (Complex.sqrt z)) =O[𝓝[Complex.slitPlane] 0] fun _ ↦ (1 : ℝ) :=
    ((hh.continuousAt_deriv one_ne_zero).tendsto.isBigO_one ℝ).comp_tendsto hs
  have hroot : (fun z : ℂ ↦ z ^ (-1 / 2 : ℂ) / 2) =O[𝓝[Complex.slitPlane] 0]
      fun z ↦ ‖z‖ ^ (-1 / 2 : ℝ) := by
    refine .of_norm_le fun z ↦ ?_
    have h := Complex.norm_cpow_real z (-1 / 2)
    push_cast at h
    rw [norm_div, h, Complex.norm_ofNat]
    exact half_le_self (by positivity)
  refine (hroot.smul hO).congr' ?_ (by simp)
  filter_upwards [hs.eventually hd, self_mem_nhdsWithin] with z hz hzs
  exact (hz.hasDerivAt.scomp z (Complex.hasDerivAt_sqrt hzs)).deriv.symm
