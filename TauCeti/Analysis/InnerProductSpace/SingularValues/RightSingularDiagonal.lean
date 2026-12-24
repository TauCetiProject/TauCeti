/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Diagonal modifications in the right singular basis

Let `(vᵢ)` be the right singular basis of a linear map `A` between finite-dimensional inner product
spaces, and let `D` be the diagonal operator with entries `cᵢ` in it. Then the right singular
vectors are Gram eigenvectors of `A D`, so the singular values of `A D` are the numbers
`‖cᵢ‖ σᵢ(A)`, listed in nonincreasing order
(`LinearMap.exists_equiv_singularValues_comp_toLin_diagonal_rightSingularBasis`).
-/

public section

open Module

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The right singular vector `vᵢ` of `A` is a Gram eigenvector of `A D`, for the diagonal
operator `D` with entries `c` in the right singular basis, with eigenvalue `(‖cᵢ‖ σᵢ)²`. -/
private theorem adjoint_comp_self_comp_toLin_diagonal_rightSingularBasis (A : E →ₗ[𝕜] F)
    (c : Fin (finrank 𝕜 E) → 𝕜) (i : Fin (finrank 𝕜 E)) :
    (LinearMap.adjoint (A ∘ₗ Matrix.toLin A.rightSingularBasis.toBasis
        A.rightSingularBasis.toBasis (Matrix.diagonal c)) ∘ₗ
      (A ∘ₗ Matrix.toLin A.rightSingularBasis.toBasis A.rightSingularBasis.toBasis
        (Matrix.diagonal c))) (A.rightSingularBasis i) =
      (((‖c i‖ * A.singularValues i) ^ 2 : ℝ) : 𝕜) • A.rightSingularBasis i := by
  set v := A.rightSingularBasis
  have hD : LinearMap.adjoint (Matrix.toLin v.toBasis v.toBasis (Matrix.diagonal c)) =
      Matrix.toLin v.toBasis v.toBasis (Matrix.diagonal (star c)) := by
    rw [← Matrix.toLin_conjTranspose, Matrix.diagonal_conjTranspose]
  have hA : LinearMap.adjoint A (A (v i)) = ((A.singularValues i ^ 2 : ℝ) : 𝕜) • v i :=
    A.adjoint_comp_self_rightSingularBasis i
  simp only [LinearMap.adjoint_comp, hD, LinearMap.comp_apply, Matrix.toLin_diagonal_apply_self,
    map_smul, hA, smul_smul]
  congr 1
  simp only [Pi.star_apply, RCLike.star_def, mul_pow, RCLike.ofReal_mul, RCLike.ofReal_pow]
  rw [← RCLike.mul_conj]
  ring

/-- **Singular values of a diagonal modification.** Let `(vᵢ)` be the right singular basis of `A`
and `D` the diagonal operator with entries `cᵢ` in it. Then the singular values of `A D` are the
numbers `‖cᵢ‖ σᵢ(A)`, listed in nonincreasing order by a permutation `π`. -/
theorem exists_equiv_singularValues_comp_toLin_diagonal_rightSingularBasis
    (A : E →ₗ[𝕜] F) (c : Fin (finrank 𝕜 E) → 𝕜) :
    ∃ π : Fin (finrank 𝕜 E) ≃ Fin (finrank 𝕜 E), ∀ k : Fin (finrank 𝕜 E),
      (A ∘ₗ Matrix.toLin A.rightSingularBasis.toBasis A.rightSingularBasis.toBasis
        (Matrix.diagonal c)).singularValues k = ‖c (π k)‖ * A.singularValues (π k) := by
  set y : Fin (finrank 𝕜 E) → ℝ := fun i ↦ ‖c i‖ * A.singularValues i
  set π := Tuple.sortDesc y
  refine ⟨π, fun k ↦ ?_⟩
  have hy (i : Fin (finrank 𝕜 E)) : 0 ≤ y i :=
    mul_nonneg (norm_nonneg _) (A.singularValues_nonneg _)
  have h := (A ∘ₗ Matrix.toLin A.rightSingularBasis.toBasis A.rightSingularBasis.toBasis
    (Matrix.diagonal c)).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (A.rightSingularBasis.reindex π.symm) (μ := fun k ↦ y (π k) ^ 2)
    (fun i j hij ↦ pow_le_pow_left₀ (hy _) (Tuple.antitone_sortDesc y hij) 2)
    (fun k ↦ by
      simpa only [OrthonormalBasis.reindex_apply, Equiv.symm_symm] using
        adjoint_comp_self_comp_toLin_diagonal_rightSingularBasis A c (π k)) k
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (hy _)).mp h

end LinearMap
