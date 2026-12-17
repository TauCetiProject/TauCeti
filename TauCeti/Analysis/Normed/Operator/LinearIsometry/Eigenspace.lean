/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.MulAction
public import TauCeti.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-!
# Eigenspaces of linear isometries

An eigenspace of a linear isometry `U` of a complete normed space, stated for the underlying linear
map `U.toLinearMap`, is complete (`LinearIsometry.completeSpace_eigenspace`). On a Hilbert space it
therefore has an orthogonal projection. An eigenvalue of a linear isometry of a normed space has
norm one (`LinearIsometry.norm_eq_one_of_hasEigenvalue`), since `U` preserves the norm of a nonzero
eigenvector.
-/

public section

namespace LinearIsometry

section

variable {R E : Type*} [CommRing R] [NormedAddCommGroup E] [Module R E] [ContinuousConstSMul R E]
  [CompleteSpace E]

/-- An eigenspace of a linear isometry of a complete normed space is complete. -/
instance completeSpace_eigenspace (U : E →ₗᵢ[R] E) (μ : R) :
    CompleteSpace (Module.End.eigenspace U.toLinearMap μ) :=
  ContinuousLinearMap.completeSpace_eigenspace U.toContinuousLinearMap μ

end

section NormSMulClass

variable {𝕜 E : Type*} [NormedCommRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]

/-- An eigenvalue of a linear isometry of a normed module has norm one. -/
theorem norm_eq_one_of_hasEigenvalue (U : E →ₗᵢ[𝕜] E) {c : 𝕜}
    (hc : Module.End.HasEigenvalue U.toLinearMap c) : ‖c‖ = 1 := by
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have h := congrArg norm hx.apply_eq_smul
  rw [coe_toLinearMap, U.norm_map, norm_smul] at h
  exact (mul_eq_right₀ (norm_ne_zero_iff.2 (Module.End.hasEigenvector_iff.1 hx).2)).1 h.symm

end NormSMulClass

end LinearIsometry
