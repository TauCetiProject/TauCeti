/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Interior.Basic

/-!
# The divergence form of a nondivergence operator with differentiable coefficients

For a matrix field `a` whose entries are differentiable at `x` and a function `g` whose
derivative is differentiable at `x`, the product rule gives

`div(a ∇g)(x) = ∑ᵢⱼ aⁱʲ(x) ∂ᵢ∂ⱼg(x) + ∑ᵢⱼ ∂ᵢaⁱʲ(x) ∂ⱼg(x)`.

So a nondivergence operator `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ` with `C¹` coefficients is the divergence-form
operator `div(a ∇ ·)` minus the first-order term with drift `(∑ᵢ ∂ᵢaⁱʲ)ⱼ`.

## Main declarations

* `TauCeti.PDE.divMatrixGradient_eq_sum_add_sum`: the product rule for `div(a ∇g)`.
-/

public section

open scoped Gradient InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The divergence form of a nondivergence operator.** If the entries of `a` are
differentiable at `x` and the derivative of `g` is differentiable at `x`, then
`div(a ∇g)(x) = ∑ᵢⱼ aⁱʲ(x) ∂ᵢ∂ⱼg(x) + ∑ᵢⱼ ∂ᵢaⁱʲ(x) ∂ⱼg(x)`. -/
theorem divMatrixGradient_eq_sum_add_sum {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y ↦ a y i j) x)
    (hg : DifferentiableAt ℝ (fderiv ℝ g) x) :
    divMatrixGradient a g x =
      (∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      ∑ i, ∑ j, fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
        fderiv ℝ g x (EuclideanSpace.single j 1) := by
  have hd (j : ι) : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j 1)) x :=
    hg.clm_apply (differentiableAt_const _)
  have hhess (i j : ι) : fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [fderiv_clm_apply hg (differentiableAt_const _)]
    simp
  have hcoord (j : ι) (y : EuclideanSpace ℝ ι) :
      (∇ g y) j = fderiv ℝ g y (EuclideanSpace.single j 1) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  have hflux (i : ι) : (fun y ↦ matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i)
      (∇ g y)) = fun y ↦ ∑ j, a y i j * fderiv ℝ g y (EuclideanSpace.single j 1) := by
    funext y
    simp [matrixBilinearForm_apply, EuclideanSpace.basisFun_apply, Matrix.mulVec,
      dotProduct, hcoord]
  have hterm (i j : ι) : DifferentiableAt ℝ
      (fun y ↦ a y i j * fderiv ℝ g y (EuclideanSpace.single j 1)) x :=
    (ha i j).mul (hd j)
  rw [divMatrixGradient_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hflux, (DifferentiableAt.fun_sum fun j _ ↦ hterm i j).lineDeriv_eq_fderiv,
    fderiv_fun_sum fun j _ ↦ hterm i j, ← Finset.sum_add_distrib]
  simp only [_root_.sum_apply, EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_fun_mul (ha i j) (hd j), ← hhess]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

end TauCeti.PDE
