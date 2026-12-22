/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Unitary eigenbases

This file constructs an orthonormal eigenbasis for a finite-dimensional complex linear isometry.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open Complex
open scoped ComplexStarModule InnerProductSpace

public noncomputable section

/-- Two commuting symmetric operators on a finite-dimensional complex inner product space have
a common orthonormal eigenbasis. -/
theorem exists_orthonormalBasis_common_eigenvectors
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {A B : V →ₗ[ℂ] V} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hAB : Commute A B) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      ∃ α β : Fin (Module.finrank ℂ V) → ℂ,
        (∀ i, A (b i) = α i • b i) ∧ ∀ i, B (b i) = β i • b i := by
  classical
  let J : ℂ × ℂ → Submodule ℂ V := fun i =>
    Module.End.eigenspace A i.2 ⊓ Module.End.eigenspace B i.1
  have hInt : DirectSum.IsInternal J := by
    simpa [J] using hA.directSum_isInternal_of_commute hB hAB
  have hOrth : OrthogonalFamily ℂ (fun i => J i) fun i => (J i).subtypeₗᵢ := by
    simpa [J] using hA.orthogonalFamily_eigenspace_inf_eigenspace hB
  let _ : Fintype {i // J i ≠ ⊥} :=
    hInt.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hInt' : DirectSum.IsInternal (fun i : {i // J i ≠ ⊥} => J i) :=
    DirectSum.isInternal_ne_bot_iff.mpr hInt
  have hOrth' : OrthogonalFamily ℂ (fun i : {i // J i ≠ ⊥} => J i)
      fun i => (J i).subtypeₗᵢ :=
    hOrth.comp Subtype.val_injective
  let idx : Fin (Module.finrank ℂ V) → {i // J i ≠ ⊥} := fun i =>
    hInt'.subordinateOrthonormalBasisIndex rfl i hOrth'
  have hmem (i) : hInt'.subordinateOrthonormalBasis rfl hOrth' i ∈ J (idx i) :=
    hInt'.subordinateOrthonormalBasis_subordinate rfl i hOrth'
  exact ⟨hInt'.subordinateOrthonormalBasis rfl hOrth', fun i ↦ (idx i).val.2,
    fun i ↦ (idx i).val.1, fun i ↦ Module.End.mem_eigenspace_iff.mp (hmem i).1,
    fun i ↦ Module.End.mem_eigenspace_iff.mp (hmem i).2⟩

/-- A finite-dimensional complex linear isometry admits an orthonormal
eigenbasis, and all of its eigenvalues have norm one. -/
theorem exists_orthonormal_eigenbasis_of_linearIsometryEquiv
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (U : V ≃ₗᵢ[ℂ] V) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      ∃ μ : Fin (Module.finrank ℂ V) → ℂ,
        (∀ i, ‖μ i‖ = 1) ∧ ∀ i, U (b i) = μ i • b i := by
  let _ := FiniteDimensional.completeSpace ℂ V
  let T : V →L[ℂ] V := U
  let A : V →ₗ[ℂ] V := (ℜ T : V →L[ℂ] V)
  let B : V →ₗ[ℂ] V := (ℑ T : V →L[ℂ] V)
  have hnormal : IsStarNormal T :=
    isStarNormal_of_mem_unitary
      (Unitary.linearIsometryEquiv.symm U).property
  have hAB : Commute A B := by
    have hc := isStarNormal_iff_commute_realPart_imaginaryPart.mp hnormal
    simpa [A, B, Commute, SemiconjBy,
      ← ContinuousLinearMap.toLinearMap_mul] using hc
  obtain ⟨b, α, β, hAeig, hBeig⟩ := exists_orthonormalBasis_common_eigenvectors
    (ℜ T).property.isSymmetric (ℑ T).property.isSymmetric hAB
  have heig (i) : U (b i) = (α i + Complex.I * β i) • b i := by
    change T (b i) = _
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T]
    change A (b i) + Complex.I • B (b i) = _
    rw [hAeig, hBeig]
    simp only [smul_smul]
    module
  refine ⟨b, fun i ↦ α i + Complex.I * β i, fun i ↦ ?_, heig⟩
  calc
    ‖α i + Complex.I * β i‖ = ‖(α i + Complex.I * β i) • b i‖ := by
      rw [norm_smul, b.orthonormal.1 i, mul_one]
    _ = ‖U (b i)‖ := congrArg norm (heig i).symm
    _ = ‖b i‖ := U.norm_map _
    _ = 1 := b.orthonormal.1 i

end

end TauCetiRoadmap.VectorValuedModularFunctions
