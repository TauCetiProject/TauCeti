/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpectralSteepestDescent.Descent

/-!
# Checks for spectral steepest descent

For a linear map `G : E →ₗ[ℝ] F`, the linear function `Z ↦ tr (G† Z)` on `E →L[ℝ] F` has
gradient `G` for the trace pairing at every point. Its derivative is constant, so the Lipschitz
hypothesis of the descent bounds holds with `L = 0`.

* The norm of its derivative is `‖G‖₁`, as
  `TauCeti.UnitarilyInvariantSeminorm.norm_eq_nuclear_of_forall_apply_eq_trace_adjoint_comp`
  predicts.
* Along the polar factor it decreases by exactly `η ‖G‖₁`, so the bound of
  `TauCeti.spectral_descent_polarFactor` with `L = 0` is an equality.
-/

public section

open TauCeti TauCeti.UnitarilyInvariantSeminorm

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The derivative of `Z ↦ tr (G† Z)` has norm `‖G‖₁` at every point. -/
example (G : E →ₗ[ℝ] F) (W : E →L[ℝ] F) :
    ‖fderiv ℝ (fun Z : E →L[ℝ] F ↦ LinearMap.trace ℝ E (LinearMap.adjoint G ∘ₗ (Z : E →ₗ[ℝ] F)))
      W‖ = nuclear ℝ E F G := by
  let ℓ : (E →L[ℝ] F) →ₗ[ℝ] ℝ := LinearMap.trace ℝ E ∘ₗ
    LinearMap.llcomp ℝ E F E (LinearMap.adjoint G) ∘ₗ ContinuousLinearMap.coeLM ℝ
  have h : (fun Z : E →L[ℝ] F ↦ LinearMap.trace ℝ E (LinearMap.adjoint G ∘ₗ (Z : E →ₗ[ℝ] F))) =
      LinearMap.toContinuousLinearMap ℓ := by
    ext Z
    simp [ℓ, LinearMap.llcomp_apply']
  rw [h, ContinuousLinearMap.fderiv]
  exact norm_eq_nuclear_of_forall_apply_eq_trace_adjoint_comp fun Z ↦ by
    simp [ℓ, LinearMap.llcomp_apply']

/-- A step of size `η` along the polar factor decreases `Z ↦ tr (G† Z)` by exactly `η ‖G‖₁`. -/
example (G : E →ₗ[ℝ] F) (W : E →L[ℝ] F) (η : ℝ) :
    LinearMap.trace ℝ E (LinearMap.adjoint G ∘ₗ
        ((W - η • LinearMap.toContinuousLinearMap G.polarFactor : E →L[ℝ] F) : E →ₗ[ℝ] F)) =
      LinearMap.trace ℝ E (LinearMap.adjoint G ∘ₗ (W : E →ₗ[ℝ] F)) - η * nuclear ℝ E F G := by
  simp [LinearMap.comp_sub, LinearMap.comp_smul]
