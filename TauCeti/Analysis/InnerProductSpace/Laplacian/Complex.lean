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
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comp
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave

/-!
# The Laplacian on the complex plane and holomorphic functions

The complex plane `ℂ` is a real inner product space, so Mathlib's Laplacian `Δ` acts on functions
on `ℂ`. This file records how it interacts with holomorphic changes of variables and with
functions of one real coordinate.

* `AnalyticAt.laplacian_comp`: the **Laplacian under a holomorphic change of variables**. For `φ`
  holomorphic at `w` and `f` of class `C²` near `φ w`, `Δ (f ∘ φ) w = |φ′(w)|² Δ f (φ w)`. The
  real derivative of `φ` at `w` is multiplication by `φ′(w) = |φ′(w)| e^{i arg φ′(w)}`, a multiple
  of a rotation, and `Δ φ = 0`, so this is the chain rule
  `ContDiffAt.laplacian_fun_comp_of_fderiv_eq_smul` for a derivative that is a multiple of an
  isometry.
* `TauCeti.laplacian_comp_re`, `TauCeti.laplacian_comp_im`: for every `Y : ℝ → F`, the Laplacian
  of `w ↦ Y (Re w)` is `Y'' (Re w)`, and that of `w ↦ Y (Im w)` is `Y'' (Im w)`. These are the
  plane waves `TauCeti.laplacian_comp_inner` in the directions `1` and `I`.
* `ContDiffAt.laplacian_mul_comp_re_im`: for `X`, `Θ : ℝ → 𝔸` of class `C²` at `Re w` and
  `Im w`, the Laplacian of the separated product `w ↦ X (Re w) Θ (Im w)` is
  `X'' (Re w) Θ (Im w) + X (Re w) Θ'' (Im w)`. It is the product rule
  `ContDiffAt.laplacian_fun_mul_complex`, whose mixed terms vanish by
  `TauCeti.fderiv_comp_inner`; `Differentiable.laplacian_mul_comp_ofReal_re_im` is the case of
  entire `X`, `Θ : ℂ → ℂ` restricted to the real axis.
-/

public section

namespace TauCeti

open Complex InnerProductSpace Laplacian

/-- **The Laplacian under a holomorphic change of variables.** For `φ : ℂ → ℂ` holomorphic at
`w` and `f : ℂ → F` of class `C²` near `φ w`, `Δ (f ∘ φ) w = |φ′(w)|² Δ f (φ w)`. -/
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

section Coordinates

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For every `Y : ℝ → F`, the Laplacian of `w ↦ Y (Re w)` is `Y'' (Re w)`. -/
theorem laplacian_comp_re (Y : ℝ → F) (w : ℂ) :
    Δ (fun z : ℂ ↦ Y z.re) w = deriv (deriv Y) w.re := by
  simpa [Complex.inner] using laplacian_comp_inner Y (1 : ℂ) w

/-- For every `Y : ℝ → F`, the Laplacian of `w ↦ Y (Im w)` is `Y'' (Im w)`. -/
theorem laplacian_comp_im (Y : ℝ → F) (w : ℂ) :
    Δ (fun z : ℂ ↦ Y z.im) w = deriv (deriv Y) w.im := by
  simpa [Complex.inner] using laplacian_comp_inner Y I w

end Coordinates

/-- For `X`, `Θ : ℝ → 𝔸` of class `C²` at `Re w` and `Im w`, the Laplacian of the separated
product `z ↦ X (Re z) Θ (Im z)` at `w` is `X'' (Re w) Θ (Im w) + X (Re w) Θ'' (Im w)`. -/
theorem _root_.ContDiffAt.laplacian_mul_comp_re_im {𝔸 : Type*} [NormedCommRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {X Θ : ℝ → 𝔸} {w : ℂ} (hX : ContDiffAt ℝ 2 X w.re)
    (hΘ : ContDiffAt ℝ 2 Θ w.im) :
    Δ (fun z : ℂ ↦ X z.re * Θ z.im) w =
      deriv (deriv X) w.re * Θ w.im + X w.re * deriv (deriv Θ) w.im := by
  have hXr : ContDiffAt ℝ 2 (fun z : ℂ ↦ X z.re) w := hX.comp w reCLM.contDiff.contDiffAt
  have hΘi : ContDiffAt ℝ 2 (fun z : ℂ ↦ Θ z.im) w := hΘ.comp w imCLM.contDiff.contDiffAt
  -- The mixed terms vanish: `z ↦ X (Re z)` is constant along `I`, `z ↦ Θ (Im z)` along `1`.
  have hX' : fderiv ℝ (fun z : ℂ ↦ X z.re) w I = 0 := by
    simpa [Complex.inner] using congrArg (· I) (fderiv_comp_inner X (1 : ℂ) w)
  have hΘ' : fderiv ℝ (fun z : ℂ ↦ Θ z.im) w 1 = 0 := by
    simpa [Complex.inner] using congrArg (· 1) (fderiv_comp_inner Θ I w)
  rw [hXr.laplacian_fun_mul_complex hΘi, hX', hΘ', laplacian_comp_re, laplacian_comp_im]
  ring

/-- For entire `X`, `Θ : ℂ → ℂ`, the Laplacian of the separated product `w ↦ X (Re w) Θ (Im w)`
is `X'' (Re w) Θ (Im w) + X (Re w) Θ'' (Im w)`. -/
theorem _root_.Differentiable.laplacian_mul_comp_ofReal_re_im {X Θ : ℂ → ℂ}
    (hX : Differentiable ℂ X) (hΘ : Differentiable ℂ Θ) (w : ℂ) :
    Δ (fun w : ℂ ↦ X w.re * Θ w.im) w =
      deriv (deriv X) w.re * Θ w.im + X w.re * deriv (deriv Θ) w.im := by
  -- Restricted to the real axis, an entire function has the same first two derivatives.
  have hres {Y : ℂ → ℂ} (hY : Differentiable ℂ Y) (t : ℝ) :
      deriv (deriv fun s : ℝ ↦ Y s) t = deriv (deriv Y) t := by
    have h₁ : deriv (fun s : ℝ ↦ Y s) = fun s : ℝ ↦ deriv Y (s : ℂ) :=
      funext fun s ↦ (hY (s : ℂ)).hasDerivAt.comp_ofReal.deriv
    rw [h₁]
    exact ((hY.analyticAt t).deriv.differentiableAt.hasDerivAt.comp_ofReal).deriv
  have hC {Y : ℂ → ℂ} (hY : Differentiable ℂ Y) (t : ℝ) : ContDiffAt ℝ 2 (fun s : ℝ ↦ Y s) t :=
    (((hY.contDiff (n := 2)).restrict_scalars ℝ).comp ofRealCLM.contDiff).contDiffAt
  rw [(hC hX w.re).laplacian_mul_comp_re_im (hC hΘ w.im), hres hX, hres hΘ]

end TauCeti
