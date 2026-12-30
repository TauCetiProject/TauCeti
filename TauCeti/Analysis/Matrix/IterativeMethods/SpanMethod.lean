/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.IterativeMethods.ConjugateGradient
public import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov
public import TauCeti.Analysis.Optimization.SpanMethod.Basic
import TauCeti.Analysis.Matrix.IterativeMethods.HestenesStiefel

/-!
# First-order methods on quadratic functions are Krylov methods

Minimizing the quadratic function `f y = ⟪A y, y⟫ / 2 - ⟪b, y⟫` of a real positive definite matrix
`A` is solving `A x = b`, and the gradient of `f` at `y` is `A y - b`, the negative of the residual.
A *span method* (`TauCeti.IsSpanFirstOrder`) moves only along gradients it has seen, as gradient
descent with any step sizes and the heavy-ball method do. On `f` its `k`-th iterate therefore lies
in the affine Krylov space `x₀ + K_k(A, b - A x₀)`, over which conjugate gradients minimizes the
energy norm of the error.

So no span method has a smaller energy error than conjugate gradients at any step, and none
reaches the solution in fewer steps than the spectral measure of `A` at the initial residual has
atoms. The first bound is attained within the class: the residuals of conjugate gradients span the
Krylov spaces, so conjugate gradients is itself a span method. Every lower bound for the error over
the affine Krylov space is thus a lower bound for all first-order span methods.

The statements ask of `f` only that its gradient is `y ↦ A y - b`; for the quadratic function of a
symmetric matrix this is
`LinearMap.IsSymmetric.gradient_inner_apply_self_div_two_sub_inner`.

## Main results

* `TauCeti.isSpanFirstOrder_iff_sub_mem_span_residual`: the span condition in terms of residuals.
* `TauCeti.IsSpanFirstOrder.sub_mem_krylov`: the iterates lie in the affine Krylov spaces.
* `TauCeti.isSpanFirstOrder_of_isCGIterate`: conjugate gradients is a span method.
* `Matrix.IsCGIterate.isLeast_energyNorm_sub_isSpanFirstOrder`: the energy error of the `k`-th
  conjugate gradient iterate is the least one among all span methods from the same starting point.
* `TauCeti.IsSpanFirstOrder.ncard_support_le_of_mulVec_eq`: a lower bound for the number of
  steps a span method needs to reach the solution.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, Assumption 2.1.4, p. 69 (span methods).
* M. R. Hestenes, E. Stiefel, *Methods of conjugate gradients for solving linear systems*,
  J. Res. Nat. Bur. Standards 49 (1952), 409–436.
-/

public section

open Matrix Set Submodule WithLp
open scoped ComplexOrder Gradient Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
  {f : EuclideanSpace ℝ ι → ℝ}

namespace TauCeti

variable {x : ℕ → EuclideanSpace ℝ ι}

/-- For a function with gradient `y ↦ A y - b`, a span method is an iteration whose `k`-th iterate
lies in `x 0` plus the span of the residuals `b - A x i`, `i < k`. -/
theorem isSpanFirstOrder_iff_sub_mem_span_residual
    (hf : ∀ y, ∇ f y = toEuclideanCLM (𝕜 := ℝ) A y - toLp 2 b) :
    IsSpanFirstOrder f x ↔ ∀ k, ofLp (x k) - ofLp (x 0) ∈
      span ℝ ((fun i ↦ b - A *ᵥ ofLp (x i)) '' Iio k) := by
  rw [isSpanFirstOrder_iff]
  refine forall_congr' fun k ↦ ?_
  have hset : (fun i ↦ b - A *ᵥ ofLp (x i)) '' Iio k =
      WithLp.linearEquiv 2 ℝ (ι → ℝ) '' (-((fun i ↦ ∇ f (x i)) '' Iio k)) := by
    rw [← image_neg_eq_neg, image_image, image_image]
    exact image_congr fun i _ ↦ by simp [hf]
  rw [hset, ← LinearEquiv.coe_toLinearMap, span_image, span_neg, mem_map_equiv,
    coe_symm_linearEquiv, toLp_sub, toLp_ofLp, toLp_ofLp]

/-- **Span methods on quadratic functions are Krylov methods.** On a function with gradient
`y ↦ A y - b`, the `k`-th iterate of a span method, such as gradient descent with any step sizes or
the heavy-ball method, lies in the affine Krylov space `x 0 + K_k(A, b - A x 0)`. -/
theorem IsSpanFirstOrder.sub_mem_krylov (hx : IsSpanFirstOrder f x)
    (hf : ∀ y, ∇ f y = toEuclideanCLM (𝕜 := ℝ) A y - toLp 2 b) (k : ℕ) :
    ofLp (x k) - ofLp (x 0) ∈ krylov A (b - A *ᵥ ofLp (x 0)) k :=
  sub_mem_krylov_of_forall_sub_mem_span (x := fun i ↦ ofLp (x i))
    ((isSpanFirstOrder_iff_sub_mem_span_residual hf).1 hx) k

/-- **Conjugate gradients is a span method.** For positive definite `A`, the conjugate gradient
iterates for `A x = b` form a span method for every function with gradient `y ↦ A y - b`. -/
theorem isSpanFirstOrder_of_isCGIterate (hA : A.PosDef)
    (hf : ∀ y, ∇ f y = toEuclideanCLM (𝕜 := ℝ) A y - toLp 2 b) {x₀ : ι → ℝ} {x : ℕ → ι → ℝ}
    (hx : ∀ k, IsCGIterate A b x₀ k (x k)) : IsSpanFirstOrder f fun k ↦ toLp 2 (x k) := by
  refine (isSpanFirstOrder_iff_sub_mem_span_residual hf).2 fun k ↦ ?_
  rw [← krylov_eq_span_residual hA hx k, isCGIterate_zero_iff.1 (hx 0)]
  exact (hx k).sub_mem_krylov

end TauCeti

open TauCeti

/-- **Conjugate gradients is the optimal span method.** Let `A` be positive definite and let `f`
have gradient `y ↦ A y - b`. Among all span methods on `f` started at `x₀`, the least energy norm of
the error after `k` steps is that of the `k`-th conjugate gradient iterate. -/
theorem Matrix.IsCGIterate.isLeast_energyNorm_sub_isSpanFirstOrder (hA : A.PosDef)
    (hf : ∀ y, ∇ f y = toEuclideanCLM (𝕜 := ℝ) A y - toLp 2 b) {x₀ x : ι → ℝ} {k : ℕ}
    (hx : IsCGIterate A b x₀ k x) :
    IsLeast {e | ∃ z, IsSpanFirstOrder f z ∧ ofLp (z 0) = x₀ ∧
      energyNorm A (ofLp (z k) - A⁻¹ *ᵥ b) = e} (energyNorm A (x - A⁻¹ *ᵥ b)) := by
  constructor
  · have hz := isCGIterate_fst_hsIterate hA b x₀
    exact ⟨_, isSpanFirstOrder_of_isCGIterate hA hf hz, isCGIterate_zero_iff.1 (hz 0),
      by rw [hx.unique hA (hz k)]⟩
  · rintro _ ⟨z, hz, rfl, rfl⟩
    exact hx.energyNorm_le (hz.sub_mem_krylov hf k)

/-- **A lower bound for the number of steps of a span method.** Let `A` be symmetric, possibly
singular or indefinite. If a span method on a function with gradient `y ↦ A y - b` reaches a
solution of `A x = b`, that is a stationary point, at step `k`, then `k` is at least the number of
atoms of the scalar spectral measure of `A` at the initial residual. For positive definite `A`,
conjugate gradients needs exactly this number of steps (`Matrix.IsCGIterate.eq_inv_mulVec_iff`). -/
theorem TauCeti.IsSpanFirstOrder.ncard_support_le_of_mulVec_eq
    {x : ℕ → EuclideanSpace ℝ ι} (hx : IsSpanFirstOrder f x) (hA : A.IsHermitian)
    (hf : ∀ y, ∇ f y = toEuclideanCLM (𝕜 := ℝ) A y - toLp 2 b) {k : ℕ}
    (hk : A *ᵥ ofLp (x k) = b) :
    (hA.vectorSpectralMeasure (b - A *ᵥ ofLp (x 0))).support.ncard ≤ k :=
  hA.ncard_support_vectorSpectralMeasure_le_of_sub_mem_krylov (hx.sub_mem_krylov hf k) hk
