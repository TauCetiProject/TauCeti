/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.NormalOperator
import TauCeti.Analysis.Normed.Operator.LinearIsometry.Eigenspace

/-!
# Unitary eigenbases

A finite-dimensional complex linear isometry is a normal operator, so the spectral theorem for
normal operators gives it an orthonormal eigenbasis; its eigenvalues have norm one.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open scoped InnerProductSpace

public noncomputable section

/-- A finite-dimensional complex linear isometry admits an orthonormal
eigenbasis, and all of its eigenvalues have norm one. -/
theorem exists_orthonormal_eigenbasis_of_linearIsometryEquiv
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (U : V ≃ₗᵢ[ℂ] V) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      ∃ μ : Fin (Module.finrank ℂ V) → ℂ,
        (∀ i, ‖μ i‖ = 1) ∧ ∀ i, U (b i) = μ i • b i := by
  have : IsStarNormal U.toLinearMap := by
    refine ⟨?_⟩
    rw [LinearMap.star_eq_adjoint, U.adjoint_toLinearMap_eq_symm]
    change U.symm.toLinearMap * U.toLinearMap = U.toLinearMap * U.symm.toLinearMap
    ext x
    simp
  obtain ⟨b, μ, hb⟩ := U.toLinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
    (ι := Fin (Module.finrank ℂ V)) (Fintype.card_fin _)
  refine ⟨b, μ, fun i ↦ U.toLinearIsometry.norm_eq_one_of_hasEigenvalue ?_, hb⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (hb i), b.orthonormal.ne_zero i⟩

end

end TauCetiRoadmap.VectorValuedModularFunctions
