/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comp

/-!
# The Laplacian on the complex plane and holomorphic functions

The complex plane `ℂ` is a real inner product space, so Mathlib's Laplacian `Δ` acts on functions
on `ℂ`. This file records how it interacts with holomorphic functions.

* `AnalyticAt.laplacian_comp`, `TauCeti.laplacian_comp_of_analyticAt`: the **conformal
  Laplacian**. For `φ` holomorphic at `w` and `f` of class `C²` near `φ w`,
  `Δ (f ∘ φ) w = |φ′(w)|² Δ f (φ w)`. The real derivative of `φ` at `w` is multiplication by
  `φ′(w) = |φ′(w)| e^{i arg φ′(w)}`, a multiple of a rotation, and `Δ φ = 0`, so this is the
  conformal case of the chain rule `ContDiffAt.laplacian_fun_comp_of_fderiv_eq_smul`.
* `TauCeti.laplacian_comp_ofReal_re`, `TauCeti.laplacian_comp_ofReal_im`: for a function `Y` of
  class `C²` in the complex sense (for instance an entire function), the Laplacian of
  `w ↦ Y (Re w)` is `Y'' (Re w)`, and that of `w ↦ Y (Im w)` is `Y'' (Im w)`.
* `TauCeti.laplacian_mul_comp_ofReal_re_im`: for entire `X`, `Θ`, the Laplacian of the separated
  product `w ↦ X (Re w) Θ (Im w)` is `X'' (Re w) Θ (Im w) + X (Re w) Θ'' (Im w)`.
-/

public section

namespace TauCeti

open Complex InnerProductSpace Laplacian Real

/-- **The conformal Laplacian.** For `φ : ℂ → ℂ` holomorphic at `w` and `f : ℂ → F` of class
`C²` near `φ w`, `Δ (f ∘ φ) w = |φ′(w)|² Δ f (φ w)`. -/
theorem _root_.AnalyticAt.laplacian_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℂ → ℂ} {f : ℂ → F} {w : ℂ} (hφ : AnalyticAt ℂ φ w) (hf : ContDiffAt ℝ 2 f (φ w)) :
    Δ (f ∘ φ) w = ‖deriv φ w‖ ^ 2 • Δ f (φ w) := by
  -- The real derivative of `φ` is multiplication by `φ′(w) = |φ′(w)| e^{i arg φ′(w)}`.
  have hφ' : fderiv ℝ φ w =
      ‖deriv φ w‖ • (rotation (Circle.exp (arg (deriv φ w))) : ℂ →L[ℝ] ℂ) := by
    rw [(hφ.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, LinearIsometryEquiv.coe_coe'', rotation_apply,
      Circle.coe_exp, real_smul, smul_eq_mul]
    rw [← mul_assoc, norm_mul_exp_arg_mul_I, mul_comm]
  have hΔφ : Δ φ w = 0 := hφ.harmonicAt.2.self_of_nhds
  rw [Function.comp_def, hf.laplacian_fun_comp_of_fderiv_eq_smul
    ((hφ.contDiffAt (n := 2)).restrict_scalars ℝ) hφ', hΔφ, map_zero, add_zero]

/-- **The conformal Laplacian** for complex-valued `f`: for `φ : ℂ → ℂ` holomorphic at `w` and
`f : ℂ → ℂ` of class `C²` near `φ w`, `Δ (f ∘ φ) w = |φ′(w)|² Δ f (φ w)`. -/
theorem laplacian_comp_of_analyticAt {φ f : ℂ → ℂ} {w : ℂ} (hφ : AnalyticAt ℂ φ w)
    (hf : ContDiffAt ℝ 2 f (φ w)) :
    Δ (f ∘ φ) w = ((‖deriv φ w‖ ^ 2 : ℝ) : ℂ) * Δ f (φ w) := by
  rw [hφ.laplacian_comp hf, real_smul]

section VectorValued

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {Y : ℂ → F}

/-- For a function `Y` of class `C²` in the complex sense, the Laplacian of `w ↦ Y (Re w)` is
`Y'' (Re w)`. -/
theorem laplacian_comp_ofReal_re (hY : ContDiff ℂ 2 Y) (w : ℂ) :
    Δ (fun w : ℂ ↦ Y w.re) w = deriv (deriv Y) w.re := by
  have h := (ofRealCLM.comp reCLM).iteratedFDeriv_comp_right
    (hY.restrict_scalars ℝ) w le_rfl
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, reCLM_apply, ofRealCLM_apply]
    at h
  have h1 : (fun i ↦ (ofRealCLM.comp reCLM) (![1, 1] i)) = ![(1 : ℂ), 1] := by
    ext i; fin_cases i <;> simp
  have hI : (fun i ↦ (ofRealCLM.comp reCLM) (![I, I] i)) = 0 := by
    ext i; fin_cases i <;> simp
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, h,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, h1, hI,
    ContinuousMultilinearMap.map_zero, add_zero]
  rw [← ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ) hY.contDiffAt]
  simp [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ]

/-- For a function `Y` of class `C²` in the complex sense, the Laplacian of `w ↦ Y (Im w)` is
`Y'' (Im w)`. -/
theorem laplacian_comp_ofReal_im (hY : ContDiff ℂ 2 Y) (w : ℂ) :
    Δ (fun w : ℂ ↦ Y w.im) w = deriv (deriv Y) w.im := by
  -- `Im w = Re (-I w)`, and multiplication by `-I` is a rotation.
  have h := congrFun (laplacian_comp_linearIsometryEquiv_right
    (rotation (Circle.exp (-(π / 2)))) fun w : ℂ ↦ Y w.re) w
  have hrot : ∀ z : ℂ, rotation (Circle.exp (-(π / 2))) z = -I * z := fun z ↦ by
    rw [rotation_apply, Circle.coe_exp]
    push_cast
    rw [neg_mul, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  simp only [Function.comp_def, hrot, laplacian_comp_ofReal_re hY] at h
  simpa using h

end VectorValued

variable {X Θ : ℂ → ℂ}

/-- For entire functions `X` and `Θ`, the Laplacian of the separated product
`w ↦ X (Re w) Θ (Im w)` is `X'' (Re w) Θ (Im w) + X (Re w) Θ'' (Im w)`. -/
theorem laplacian_mul_comp_ofReal_re_im (hX : Differentiable ℂ X) (hΘ : Differentiable ℂ Θ)
    (w : ℂ) :
    Δ (fun w : ℂ ↦ X w.re * Θ w.im) w =
      deriv (deriv X) w.re * Θ w.im + X w.re * deriv (deriv Θ) w.im := by
  have hXr : ContDiff ℝ 2 fun w : ℂ ↦ X w.re :=
    ((hX.contDiff (n := 2)).restrict_scalars ℝ).comp (ofRealCLM.comp reCLM).contDiff
  have hΘi : ContDiff ℝ 2 fun w : ℂ ↦ Θ w.im :=
    ((hΘ.contDiff (n := 2)).restrict_scalars ℝ).comp (ofRealCLM.comp imCLM).contDiff
  -- The mixed terms vanish: `w ↦ X (Re w)` is constant along `I`, `w ↦ Θ (Im w)` along `1`.
  have hX' : fderiv ℝ (fun w : ℂ ↦ X w.re) w I = 0 := by
    rw [show (fun w : ℂ ↦ X w.re) = X ∘ ofRealCLM.comp reCLM from rfl,
      (((hX _).hasFDerivAt.restrictScalars ℝ).comp w
        (ofRealCLM.comp reCLM).hasFDerivAt).fderiv]
    simp
  have hΘ' : fderiv ℝ (fun w : ℂ ↦ Θ w.im) w 1 = 0 := by
    rw [show (fun w : ℂ ↦ Θ w.im) = Θ ∘ ofRealCLM.comp imCLM from rfl,
      (((hΘ _).hasFDerivAt.restrictScalars ℝ).comp w
        (ofRealCLM.comp imCLM).hasFDerivAt).fderiv]
    simp
  rw [hXr.contDiffAt.laplacian_fun_mul_complex hΘi.contDiffAt, hX', hΘ',
    laplacian_comp_ofReal_re hX.contDiff, laplacian_comp_ofReal_im hΘ.contDiff]
  ring

end TauCeti
