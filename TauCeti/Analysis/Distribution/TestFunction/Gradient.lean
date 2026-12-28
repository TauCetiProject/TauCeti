/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gradients of test functions

The gradient is a continuous linear map from scalar test functions to vector test fields on
the same open set. This lets a test gradient serve as the input to pairings on vector test fields.

The second derivatives of a test function `φ` form the derivative `D(∇φ)` of its gradient, with
`⟪D(∇φ) v, w⟫ = ∂_v ∂_w φ` and `D(∇φ) v = ∇(∂_v φ)`. The contraction `∑ⱼₖ ∂ⱼ∂ₖφ Aⱼₖ` with an
operator `A` is the trace of `D(∇φ) A`, so it does not depend on the orthonormal basis; so is
the column sum `∑ₖ ⟪D(∇φ) eₖ, A eₖ⟫`.
-/

public section

open InnerProductSpace LineDeriv TopologicalSpace
open scoped Distributions Gradient RealInnerProductSpace

namespace TestFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Ω : Opens E}

/-- The gradient on test functions, obtained by applying the inverse Riesz map to the
Fréchet derivative. -/
noncomputable def gradientCLM : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, E) :=
  postcompCLM (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L fderivCLM ℝ ⊤ ⊤

/-- The underlying field of a bundled test gradient is the pointwise gradient. -/
@[simp]
theorem gradientCLM_apply (φ : 𝓓(Ω, ℝ)) :
    (gradientCLM φ : E → E) = ∇ (φ : E → ℝ) := by
  funext x
  simp [gradientCLM, gradient]

/-- A test function and its gradient are bounded on `Ω` by a common constant. -/
theorem exists_abs_le_and_norm_gradient_le (φ : 𝓓(Ω, ℝ)) :
    ∃ M : ℝ, (∀ x ∈ Ω, |φ x| ≤ M) ∧ ∀ x ∈ Ω, ‖∇ (φ : E → ℝ) x‖ ≤ M := by
  obtain ⟨M, -, hφ, hgrad⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  exact ⟨M, fun x _ => hφ x, fun x _ => hgrad x⟩

/-- The derivative of the gradient of a test function, in terms of iterated directional
derivatives: `⟪D(∇φ) v, w⟫ = ∂_v ∂_w φ`. -/
theorem inner_fderiv_gradient_apply (φ : 𝓓(Ω, ℝ)) (v w x : E) :
    ⟪fderiv ℝ (∇ (φ : E → ℝ)) x v, w⟫ = (∂_{v} (∂_{w} φ)) x := by
  rw [TauCeti.inner_fderiv_gradient, iteratedFDeriv_two_apply]
  simp only [lineDerivOp_eq_lineDerivCLM ℝ, lineDerivCLM_lineDerivCLM_apply φ le_top le_top]
  simp

/-- The derivative of `∇φ` in the direction `v` is the gradient of `∂_v φ`. -/
theorem fderiv_gradient_apply (φ : 𝓓(Ω, ℝ)) (v x : E) :
    fderiv ℝ (∇ (φ : E → ℝ)) x v = ∇ (∂_{v} φ : 𝓓(Ω, ℝ)) x := by
  rw [coe_lineDerivOp_eq_fderiv]
  exact (φ.contDiff.of_le (by simp)).contDiffAt.fderiv_gradient_apply v

/-- Directional derivatives commute with the gradient of test functions: `∂_v ∇φ = ∇(∂_v φ)`. -/
theorem lineDerivOp_gradientCLM (v : E) (φ : 𝓓(Ω, ℝ)) :
    ∂_{v} (gradientCLM φ : 𝓓(Ω, E)) = gradientCLM (∂_{v} φ) := by
  ext x
  rw [lineDerivOp_apply_eq_fderiv, gradientCLM_apply, fderiv_gradient_apply, gradientCLM_apply]

/-- The trace of `D(∇φ) A`, for a test function `φ` and an operator `A`, is the column sum
`∑ₖ ⟪D(∇φ) eₖ, A eₖ⟫` in every orthonormal basis, since the Hessian `D(∇φ)` is symmetric. -/
theorem trace_fderiv_gradient_comp_eq_sum_inner {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L A : E →L[ℝ] E) =
      ∑ k, ⟪fderiv ℝ (∇ (φ : E → ℝ)) x (b k), A (b k)⟫ := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, real_inner_comm,
    inner_fderiv_gradient_apply, lineDerivOp_comm, ← inner_fderiv_gradient_apply]

/-- The trace of `D(∇φ) A`, for a test function `φ` and an operator `A`, is the contraction
`∑ⱼₖ ∂ⱼ∂ₖφ Aⱼₖ` in every orthonormal basis, where `Aⱼₖ = ⟪eⱼ, A eₖ⟫`. -/
theorem trace_fderiv_gradient_comp_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L A : E →L[ℝ] E) =
      ∑ j, ∑ k, (∂_{b j} (∂_{b k} φ)) x * ⟪b j, A (b k)⟫ := by
  rw [trace_fderiv_gradient_comp_eq_sum_inner b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_fderiv_gradient_apply, lineDerivOp_comm]

end TestFunction
