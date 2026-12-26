/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Gradients on products

On the Euclidean product `WithLp 2 (E × F)` of two inner product spaces, a function
`y ↦ f y.fst` of the first factor alone has gradient `(∇f(y.fst), 0)`, and a function
`y ↦ g y.snd` of the second factor alone has gradient `(0, ∇g(y.snd))`.

For a scalar function `f` on `D × E`, with `E` a Hilbert space, the gradient of the
second-variable slice `y ↦ f (a, y)` is the Riesz representative of the derivative of `f`
restricted to the second factor. Over `ℝ`, the field of these slice gradients is `Cᵐ` when `f` is
`C^{m+1}`, in particular continuous when `f` is `C¹`. It is differentiable at every point near
which `f` is differentiable and at which the derivative of `f` is differentiable, with derivative
read off the second derivative of `f`.

## Main statements

* `HasGradientAt.comp_fst`, `TauCeti.gradient_comp_fst`: the gradient of `y ↦ f y.fst`.
* `HasGradientAt.comp_snd`, `TauCeti.gradient_comp_snd`: the gradient of `y ↦ g y.snd`.
* `TauCeti.gradient_slice_right`: `∇ (fun y ↦ f (a, y)) b = (toDual 𝕜 E).symm (df(a, b) ∘ inr)`.
* `ContDiff.gradient_slice_right`: the gradients of the second-variable slices of a
  `C^{m+1}` function of two variables are `Cᵐ` in both variables.
* `TauCeti.continuous_gradient_slice_right`: the gradients of the second-variable slices of a
  `C¹` function of two variables are continuous in both variables.
* `TauCeti.contDiffAt_gradient_slice_right`: the field `q ↦ ∇ (fun y ↦ f (q.1, y)) q.2` is `Cᵐ`
  at every point where `f` is `Cⁿ` with `m + 1 ≤ n`.
* `TauCeti.hasFDerivAt_gradient_slice_right`: the derivative of
  `q ↦ ∇ (fun y ↦ f (q.1, y)) q.2` at `p` is `X ↦ (toDual ℝ E).symm (f'' X ∘ inr)`, where `f''`
  is the derivative of `fderiv ℝ f` at `p`.
* `TauCeti.hasFDerivAt_norm_gradient_slice_right`: where the slice gradient `g` at `p` is
  nonzero, the derivative of `q ↦ ‖∇ (fun y ↦ f (q.1, y)) q.2‖` at `p` is
  `X ↦ ‖g‖⁻¹ f'' X (0, g)`.
* `ContDiffAt.hasDerivAt_gradient_slice_right`: for a jointly `C²` real function on `ℝ × E`, the
  parameter derivative of the spatial gradient is the spatial gradient of the parameter
  derivative.
-/

public section

open Filter InnerProductSpace
open scoped Gradient Topology

namespace TauCeti

section EuclideanProd

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A function of the first factor of `WithLp 2 (E × F)` with gradient `f'` at `y.fst` has
gradient `(f', 0)` at `y`. -/
theorem _root_.HasGradientAt.comp_fst {f : E → 𝕜} {f' : E} {y : WithLp 2 (E × F)}
    (hf : HasGradientAt f f' y.fst) :
    HasGradientAt (fun y : WithLp 2 (E × F) ↦ f y.fst) (WithLp.toLp 2 (f', 0)) y := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hf.comp y (WithLp.fstL 2 𝕜 E F).hasFDerivAt).congr_fderiv ?_
  ext v
  simp [WithLp.prod_inner_apply]

/-- A function of the second factor of `WithLp 2 (E × F)` with gradient `g'` at `y.snd` has
gradient `(0, g')` at `y`. -/
theorem _root_.HasGradientAt.comp_snd {g : F → 𝕜} {g' : F} {y : WithLp 2 (E × F)}
    (hg : HasGradientAt g g' y.snd) :
    HasGradientAt (fun y : WithLp 2 (E × F) ↦ g y.snd) (WithLp.toLp 2 (0, g')) y := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine (hg.comp y (WithLp.sndL 2 𝕜 E F).hasFDerivAt).congr_fderiv ?_
  ext v
  simp [WithLp.prod_inner_apply]

/-- The gradient of a function of the first factor of `WithLp 2 (E × F)` is
`(∇f(y.fst), 0)`. -/
theorem gradient_comp_fst (f : E → 𝕜) (y : WithLp 2 (E × F)) :
    ∇ (fun y : WithLp 2 (E × F) ↦ f y.fst) y = WithLp.toLp 2 (∇ f y.fst, 0) := by
  have h := (WithLp.fstL 2 𝕜 E F).fderiv_comp_right_of_rightInverse
    ((WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl 𝕜 E F) (fun _ ↦ by simp) f y
  simp only [Function.comp_def, WithLp.fstL_apply] at h
  refine ext_inner_right 𝕜 fun w ↦ ?_
  rw [inner_gradient_left, h, WithLp.prod_inner_apply]
  simp [inner_gradient_left]

/-- The gradient of a function of the second factor of `WithLp 2 (E × F)` is
`(0, ∇g(y.snd))`. -/
theorem gradient_comp_snd (g : F → 𝕜) (y : WithLp 2 (E × F)) :
    ∇ (fun y : WithLp 2 (E × F) ↦ g y.snd) y = WithLp.toLp 2 (0, ∇ g y.snd) := by
  have h := (WithLp.sndL 2 𝕜 E F).fderiv_comp_right_of_rightInverse
    ((WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr 𝕜 E F) (fun _ ↦ by simp) g y
  simp only [Function.comp_def, WithLp.sndL_apply] at h
  refine ext_inner_right 𝕜 fun w ↦ ?_
  rw [inner_gradient_left, h, WithLp.prod_inner_apply]
  simp [inner_gradient_left]

end EuclideanProd

/-- The gradient of the second-variable slice `y ↦ f (a, y)` of a function differentiable at
`(a, b)` is the Riesz representative of the derivative of `f` restricted to the second factor. -/
theorem gradient_slice_right {𝕜 D E : Type*} [RCLike 𝕜] [NormedAddCommGroup D]
    [NormedSpace 𝕜 D] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {f : D × E → 𝕜} {a : D} {b : E} (hf : DifferentiableAt 𝕜 f (a, b)) :
    ∇ (fun y ↦ f (a, y)) b =
      (toDual 𝕜 E).symm ((fderiv 𝕜 f (a, b)).comp (ContinuousLinearMap.inr 𝕜 D E)) := by
  rw [gradient, fderiv_slice_right hf]

/-- Over `ℝ`, the gradient `∇ (f a) y` of the second-variable slices of a `C^{m+1}` function of
`(a, y)` is `Cᵐ` in `(a, y)`, as is the derivative of the slices (`ContDiff.fderiv`). -/
theorem _root_.ContDiff.gradient_slice_right {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m n : WithTop ℕ∞}
    {f : D → E → ℝ} (hf : ContDiff ℝ n fun p : D × E ↦ f p.1 p.2) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m fun p : D × E ↦ ∇ (f p.1) p.2 :=
  (toDual ℝ E).symm.contDiff.comp (ContDiff.fderiv (f := fun (q : D × E) y ↦ f q.1 y)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd hmn)

/-- Over `ℝ`, the gradient `∇ (f a) y` of the second-variable slices of a `C¹` function of `(a, y)`
is continuous in `(a, y)`, as is the derivative (`TauCeti.continuous_fderiv_slice_right`). -/
theorem continuous_gradient_slice_right {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : D → E → ℝ}
    (hf : ContDiff ℝ 1 fun p : D × E ↦ f p.1 p.2) :
    Continuous fun p : D × E ↦ ∇ (f p.1) p.2 :=
  (hf.gradient_slice_right (m := 0) (by simp)).continuous

/-- Over `ℝ`, if `f` is differentiable near `p` and `fderiv ℝ f` has derivative `f''` at `p`, the
field `q ↦ ∇ (fun y ↦ f (q.1, y)) q.2` of second-variable slice gradients has derivative
`X ↦ (toDual ℝ E).symm (f'' X ∘ inr)` at `p`. -/
theorem hasFDerivAt_gradient_slice_right {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : D × E → ℝ}
    {f'' : D × E →L[ℝ] D × E →L[ℝ] ℝ} {p : D × E} (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q)
    (hf'' : HasFDerivAt (fderiv ℝ f) f'' p) :
    HasFDerivAt (fun q : D × E ↦ ∇ (fun y ↦ f (q.1, y)) q.2)
      ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((ContinuousLinearMap.compL ℝ E (D × E) ℝ).flip (ContinuousLinearMap.inr ℝ D E)).comp
          f'')) p := by
  set R := (ContinuousLinearMap.compL ℝ E (D × E) ℝ).flip (ContinuousLinearMap.inr ℝ D E)
  have hR := HasFDerivAt.comp (𝕜 := ℝ) (g := R) p R.hasFDerivAt hf''
  refine ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p
    hR).congr_of_eventuallyEq (hf.mono fun q hq ↦ ?_)
  simp [R, gradient_slice_right (a := q.1) (b := q.2) hq]

/-- Over `ℝ`, the field `q ↦ ∇ (fun y ↦ f (q.1, y)) q.2` of second-variable slice gradients is
`Cᵐ` at every point where `f` is `Cⁿ` with `m + 1 ≤ n`. -/
theorem contDiffAt_gradient_slice_right {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m n : WithTop ℕ∞}
    {f : D × E → ℝ} {p : D × E} (hf : ContDiffAt ℝ n f p) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun q : D × E ↦ ∇ (fun y ↦ f (q.1, y)) q.2) p := by
  refine ContDiffAt.gradient (f := fun q y ↦ f (q.1, y)) (g := Prod.snd) ?_ contDiffAt_snd hmn
  have h : ContDiffAt ℝ n (fun r : (D × E) × E ↦ (r.1.1, r.2)) (p, p.2) := by fun_prop
  exact hf.comp (p, p.2) h

/-- Over `ℝ`, if `f` is differentiable near `p`, `fderiv ℝ f` has derivative `f''` at `p` and the
slice gradient `g = ∇ (fun y ↦ f (p.1, y)) p.2` is nonzero, the norm
`q ↦ ‖∇ (fun y ↦ f (q.1, y)) q.2‖` of the field of second-variable slice gradients has derivative
`X ↦ ‖g‖⁻¹ f'' X (0, g)` at `p`. -/
theorem hasFDerivAt_norm_gradient_slice_right {D E : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : D × E → ℝ} {f'' : D × E →L[ℝ] D × E →L[ℝ] ℝ} {p : D × E}
    (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q) (hf'' : HasFDerivAt (fderiv ℝ f) f'' p)
    (hg : ∇ (fun y ↦ f (p.1, y)) p.2 ≠ 0) :
    HasFDerivAt (fun q : D × E ↦ ‖∇ (fun y ↦ f (q.1, y)) q.2‖)
      (‖∇ (fun y ↦ f (p.1, y)) p.2‖⁻¹ • f''.flip (0, ∇ (fun y ↦ f (p.1, y)) p.2)) p := by
  have h := (hasFDerivAt_gradient_slice_right hf hf'').norm_sq.sqrt (by simpa using hg)
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun X ↦ ?_)
  set g := ∇ (fun y ↦ f (p.1, y)) p.2
  have hX : ⟪g, (toDual ℝ E).symm ((f'' X).comp (ContinuousLinearMap.inr ℝ D E))⟫_ℝ =
      f'' X (0, g) := by
    rw [real_inner_comm, inner_toDual_symm_comp_inr]
  simp [hX, mul_assoc]

/-- For a jointly `C²` real function on `ℝ × E`, the parameter derivative of the spatial
gradient is the spatial gradient of the parameter derivative. -/
theorem _root_.ContDiffAt.hasDerivAt_gradient_slice_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℝ × E → ℝ} {t : ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f (t, x)) :
    HasDerivAt (fun s ↦ ∇ (fun y ↦ f (s, y)) x)
      (∇ (fun y ↦ deriv (fun s ↦ f (s, y)) t) x) t := by
  have hvel : ∀ᶠ z in 𝓝 x, HasDerivAt (fun s ↦ f (s, z)) (deriv (fun s ↦ f (s, z)) t) t :=
    ((continuousAt_const.prodMk continuousAt_id).eventually (hf.eventually (by simp))).mono
      fun z hz ↦
        (hasDerivAt_parameterCurve (hz.differentiableAt two_ne_zero)).differentiableAt.hasDerivAt
  have hG := ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt (G := f)
    (W := fun y ↦ deriv (fun s ↦ f (s, y)) t)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact hf) hvel
  simp only [gradient]
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hG

end TauCeti
