/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# The Hilbert–Schmidt norm of the Hessian

For a real function `u` on a finite-dimensional real inner product space, this file computes the
Hilbert–Schmidt norm of the Hessian operator `D(∇u)(x)` (`TauCeti.hessianOperator`) from the
gradients of the partial derivatives `∂ᵢu = Du(·) bᵢ` along an orthonormal basis `b`:
`‖D(∇u)(x)‖_HS² = ∑ᵢ ‖∇(∂ᵢu)(x)‖²` where `u` is of class `C²`. The Hilbert–Schmidt norm dominates
the operator norm of the second derivative, `‖D²u(x)‖ ≤ ‖D(∇u)(x)‖_HS`.

Integration by parts produces bounds on `∑ᵢ ‖∇(∂ᵢu)‖²` one partial derivative at a time; these two
facts turn them into bounds on the second derivative of `u`.

## Main results

* `ContDiffAt.sq_hilbertSchmidtNorm_hessianOperator_eq_sum`: `‖D(∇u)(x)‖_HS² = ∑ᵢ ‖∇(∂ᵢu)(x)‖²`.
* `TauCeti.norm_iteratedFDeriv_two_le_hilbertSchmidtNorm_hessianOperator`:
  `‖D²u(x)‖ ≤ ‖D(∇u)(x)‖_HS`.
-/

public section

open InnerProductSpace
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **The Hilbert–Schmidt norm of the Hessian in an orthonormal basis.** For `u` of class `C²` at
`x` and an orthonormal basis `b`, `‖D(∇u)(x)‖_HS² = ∑ᵢ ‖∇(∂ᵢu)(x)‖²`, where `∂ᵢu = Du(·) bᵢ`. -/
theorem ContDiffAt.sq_hilbertSchmidtNorm_hessianOperator_eq_sum {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    (TauCeti.hessianOperator u x).hilbertSchmidtNorm ^ 2 =
      ∑ i, ‖∇ (fun y ↦ fderiv ℝ u y (b i)) x‖ ^ 2 := by
  rw [← TauCeti.fderiv_gradient, ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_sum _ b]
  simp only [hu.fderiv_gradient_apply]

namespace TauCeti

/-- The operator norm of the second derivative is at most the Hilbert–Schmidt norm of the Hessian
operator: `‖D²u(x)‖ ≤ ‖D(∇u)(x)‖_HS`. No regularity of `u` is needed. -/
theorem norm_iteratedFDeriv_two_le_hilbertSchmidtNorm_hessianOperator [FiniteDimensional ℝ E]
    (u : E → ℝ) (x : E) :
    ‖iteratedFDeriv ℝ 2 u x‖ ≤ (hessianOperator u x).hilbertSchmidtNorm := by
  rw [← norm_fderiv_gradient, fderiv_gradient]
  let b := (stdOrthonormalBasis ℝ E).toHilbertBasis
  exact (hessianOperator u x).norm_le_hilbertSchmidtNorm b
    ((hessianOperator u x).hilbertSchmidtEnergy_ne_top b)

end TauCeti
