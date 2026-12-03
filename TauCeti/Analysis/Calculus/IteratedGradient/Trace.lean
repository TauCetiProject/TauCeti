/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Matrix.Contraction

/-!
# The trace of a second-order iterated gradient along a linear isometry

A second-order iterated gradient `A : E →L[ℝ] E` is an endomorphism, and its trace is the
Laplacian when `A` is a Hessian. Pulling `A` back along a linear isometry `e : E ≃ₗᵢ[ℝ] E'`
(`LinearIsometryEquiv.iteratedGradientCongr`) conjugates it by `e`, so the trace does not change
(`LinearIsometryEquiv.trace_iteratedGradientCongr_symm_one`). This is the invariance of the
Laplacian under isometries, at the level of the Hessian fields that weak second derivatives
take values in. More generally, for an endomorphism `B` of `E`, the trace of `B` composed with
the pullback of `A` along `e` is that of `(e B e⁻¹) ∘ A`
(`LinearIsometryEquiv.trace_comp_iteratedGradientCongr_symm_one`): a constant coefficient
operator `tr (B ∘ D²u)` transforms by conjugating its coefficient. In coordinates, for a linear
isometry `e : ℝⁿ ≃ V` and a matrix `A`, the contraction `∑ᵢⱼ Aᵢⱼ ⟪H' eᵢ, eⱼ⟫` of the pullback `H'`
of `H` along `e` is the trace of `(e A e⁻¹) ∘ H`
(`LinearIsometryEquiv.contraction_iteratedGradientCongr_symm_one`).
-/

public section

namespace LinearIsometryEquiv

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] (e : E ≃ₗᵢ[ℝ] E')

/-- The pullback of a second-order iterated gradient `A` along a linear isometry `e` is a conjugate
of it, so its composite with an endomorphism `B` has the trace of `(e B e⁻¹) ∘ A`. -/
theorem trace_comp_iteratedGradientCongr_symm_one (B : E →L[ℝ] E)
    (A : TauCeti.IteratedGradient E' 1) :
    LinearMap.trace ℝ E (B ∘L (e.iteratedGradientCongr 1).symm A : E →L[ℝ] E) =
      LinearMap.trace ℝ E' (((e : E →L[ℝ] E') ∘L B ∘L (e.symm : E' →L[ℝ] E)) ∘L A :
        E' →L[ℝ] E') := by
  rw [iteratedGradientCongr_symm_succ_apply, iteratedGradientCongr_zero,
    ← LinearMap.trace_conj' _ e.toLinearEquiv]
  congr 1
  ext x
  simp [LinearEquiv.conj_apply]

/-- The pullback of a second-order iterated gradient along a linear isometry is a conjugate of it,
so it has the same trace. -/
theorem trace_iteratedGradientCongr_symm_one (A : TauCeti.IteratedGradient E' 1) :
    LinearMap.trace ℝ E ((e.iteratedGradientCongr 1).symm A : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ E' (A : E' →ₗ[ℝ] E') := by
  simpa using trace_comp_iteratedGradientCongr_symm_one e (ContinuousLinearMap.id ℝ E) A

/-- The contraction with a matrix `A` of the pullback of an endomorphism `H` of `V` along a linear
isometry `e : ℝⁿ ≃ V` is the trace of the conjugated operator `e ∘ A ∘ e⁻¹` composed with `H`. -/
theorem contraction_iteratedGradientCongr_symm_one {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V)
    (A : Matrix (Fin n) (Fin n) ℝ) (H : TauCeti.IteratedGradient V 1) :
    Matrix.contraction A ((e.iteratedGradientCongr 1).symm H) =
      TauCeti.traceCLM ℝ V (((e : EuclideanSpace ℝ (Fin n) →L[ℝ] V) ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) A ∘L (e.symm : V →L[ℝ] EuclideanSpace ℝ (Fin n))) ∘L
          H) := by
  rw [Matrix.contraction_apply_eq_traceCLM, TauCeti.traceCLM_apply, TauCeti.traceCLM_apply,
    trace_comp_iteratedGradientCongr_symm_one]

end LinearIsometryEquiv
