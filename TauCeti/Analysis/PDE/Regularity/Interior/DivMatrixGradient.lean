/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The divergence form of a nondivergence operator with differentiable coefficients

For a matrix field `a` whose entries are differentiable at `x` and a function `g` whose
derivative is differentiable at `x`, the product rule gives

`div(a ∇g)(x) = ∑ᵢⱼ aⁱʲ(x) ∂ᵢ∂ⱼg(x) + ∑ᵢⱼ ∂ᵢaⁱʲ(x) ∂ⱼg(x)`.

So a nondivergence operator `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ` with `C¹` coefficients is the divergence-form
operator `div(a ∇ ·)` minus the first-order term with drift `(∑ᵢ ∂ᵢaⁱʲ)ⱼ`.

The directional derivatives use the standard orthonormal basis.

## Main declarations

* `TauCeti.PDE.divMatrixGradient`: the divergence of the conormal gradient.
* `TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul`:
  the product rule for `div(a ∇g)`.
-/

public section

noncomputable section

open scoped Gradient InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι]

/-- The divergence `div(a ∇ψ) = ∑ᵢ ∂ᵢ ⟨eᵢ, a ∇ψ⟩` of the conormal field of `ψ`, computed in the
standard basis. It is the zeroth-order coefficient that commuting the operator `-div(a ∇ ·)` past
a cutoff `ψ` produces. For a Lipschitz field `a` and a smooth compactly supported `ψ`, the
directional derivatives exist almost everywhere and are bounded. -/
def divMatrixGradient (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, lineDeriv ℝ (fun y => matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i) (∇ ψ y)) x
    (EuclideanSpace.basisFun ι ℝ i)

/-- The defining formula for `divMatrixGradient`: the sum of the directional derivatives of the
conormal components in the standard basis. -/
theorem divMatrixGradient_def (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (ψ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    divMatrixGradient a ψ x =
      ∑ i, lineDeriv ℝ (fun y => matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i)
        (∇ ψ y)) x (EuclideanSpace.basisFun ι ℝ i) := by
  rw [divMatrixGradient]

/-- **The divergence form of a nondivergence operator.** If the entries of `a` are
differentiable at `x` and the derivative of `g` is differentiable at `x`, then
`div(a ∇g)(x) = ∑ᵢⱼ aⁱʲ(x) ∂ᵢ∂ⱼg(x) + ∑ᵢⱼ ∂ᵢaⁱʲ(x) ∂ⱼg(x)`. -/
theorem divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y ↦ a y i j) x)
    (hg : DifferentiableAt ℝ (fderiv ℝ g) x) :
    divMatrixGradient a g x =
      (∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x
        (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)) +
      ∑ i, ∑ j, fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.basisFun ι ℝ i) *
        fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ j) := by
  have hd (j : ι) : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ j)) x :=
    hg.clm_apply (differentiableAt_const _)
  have hhess (i j : ι) : fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ j)) x
      (EuclideanSpace.basisFun ι ℝ i) =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j) := by
    rw [fderiv_clm_apply hg (differentiableAt_const _)]
    simp
  have hflux (i : ι) : (fun y ↦ matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i)
      (∇ g y)) = fun y ↦ ∑ j, a y i j * fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ j) := by
    simp only [matrixBilinearForm_basisFun_left, inner_gradient_left]
  have hterm (i j : ι) : DifferentiableAt ℝ
      (fun y ↦ a y i j * fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ j)) x :=
    (ha i j).mul (hd j)
  rw [divMatrixGradient_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hflux, (DifferentiableAt.fun_sum fun j _ ↦ hterm i j).lineDeriv_eq_fderiv,
    fderiv_fun_sum fun j _ ↦ hterm i j, ← Finset.sum_add_distrib]
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_fun_mul (ha i j) (hd j), ← hhess]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

end TauCeti.PDE
