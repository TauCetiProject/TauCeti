/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Maps
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Lift
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular

/-!
# Concrete operator spaces and complete isometries

A C⋆-algebra `A` is an operator space for the norms of `CStarMatrix m n A`, and every subspace of
an operator space is an operator space for the restricted matrix norms. In particular the
subspaces of a C⋆-algebra, for instance of `B(H)`, are operator spaces: these are the concrete
operator spaces.

The inclusion of a subspace is a complete isometry (`LinearMap.IsCompleteIsometry`). Between
C⋆-algebras, complete contractions, complete isometries and complete quotient maps may be tested
on square matrices with the C⋆-norms of `CStarMatrix`. A star homomorphism of C⋆-algebras is a
complete contraction, an injective one is a complete isometry, and a surjective one is a complete
quotient map.

## Main declarations

* `TauCeti.OperatorSpace.instCStarAlgebra`, `TauCeti.OperatorSpace.matrixNorm_eq_norm_ofMatrix`:
  the operator space structure of a C⋆-algebra.
* `TauCeti.OperatorSpace.matrixNorm_mul_le`: the matrix norms of a C⋆-algebra are
  submultiplicative.
* `CStarMatrix.norm_ofMatrix_single`: the norm of a matrix over a C⋆-algebra with a single nonzero
  entry is the norm of the entry, a case of `TauCeti.OperatorSpace.matrixNorm_single`.
* `TauCeti.OperatorSpace.induced`: the operator space structure pulled back along a linear
  isometry.
* `TauCeti.OperatorSpace.instSubmodule`, `TauCeti.OperatorSpace.matrixNorm_submodule`: subspaces
  of operator spaces.
* `Submodule.isCompleteIsometry_subtype`: the inclusion of a subspace is a complete isometry.
  `LinearMap.isCompleteContraction_codRestrict_iff`, `LinearMap.isCompleteIsometry_codRestrict_iff`:
  restricting the codomain to a subspace does not affect either property.
* `LinearMap.isCompleteContraction_iff_norm_map_le`, `LinearMap.isCompleteIsometry_iff_norm_map`,
  `LinearMap.isCompleteQuotient_iff_image_ball`: between C⋆-algebras, complete contractions,
  complete isometries and complete quotient maps are tested on the C⋆-norms of square
  `CStarMatrix`.
* `NonUnitalStarAlgHom.isCompleteContraction`, `NonUnitalStarAlgHom.isCompleteIsometry`: a star
  homomorphism is a complete contraction, and an injective one is a complete isometry, because its
  amplifications are star homomorphisms, injective when it is.
* `NonUnitalStarAlgHom.isCompleteQuotient`: a surjective star homomorphism is a complete quotient
  map, because its amplifications are surjective star homomorphisms, so every element of their
  range has a preimage of the same norm (`NonUnitalStarAlgHom.exists_apply_eq_norm_eq`).

## References

* Z.-J. Ruan, *Subspaces of C*-algebras*, J. Funct. Anal. 76 (1988), 217–230.
* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003, §1.1, §1.2 and §2.2.
* E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Math. Soc. Monographs 23, Oxford
  University Press, 2000, Chapters 2 and 3.
-/

public section

open Matrix CStarMatrix
open scoped ComplexOrder

namespace TauCeti

namespace OperatorSpace

variable {m n : Type*} [Fintype m] [Fintype n]

section CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A C⋆-algebra is an operator space for the operator norms of `CStarMatrix m n A`. -/
noncomputable instance instCStarAlgebra : OperatorSpace A where
  finMatrixNorm _ _ x := ‖ofMatrix x‖
  finMatrixNorm_nonneg _ := norm_nonneg _
  finMatrixNorm_one_one x := by
    rw [norm_ofMatrix_of_unique, Fin.default_eq_zero]
  finMatrixNorm_fromBlocks_zero₁₂_zero₂₁ x y := by
    rw [norm_ofMatrix_submatrix_equiv, norm_ofMatrix_fromBlocks_zero₁₂_zero₂₁]
  finMatrixNorm_scalarMulMul_le α x β := by exact norm_ofMatrix_scalarMulMul_le α x β

/-- The matrix norms of a C⋆-algebra are the operator norms of `CStarMatrix m n A`. -/
@[simp]
theorem matrixNorm_eq_norm_ofMatrix (x : Matrix m n A) : matrixNorm x = ‖ofMatrix x‖ :=
  (matrixNorm_def x).trans (norm_ofMatrix_submatrix_equiv x _ _)

/-- The matrix norms of a C⋆-algebra are submultiplicative, for rectangular matrices. -/
theorem matrixNorm_mul_le {l : Type*} [Fintype l] (x : Matrix l m A) (y : Matrix m n A) :
    matrixNorm (x * y) ≤ matrixNorm x * matrixNorm y := by
  have h : ofMatrix (x * y) = ofMatrix x * ofMatrix y := by
    ext i j
    simp [Matrix.mul_apply, CStarMatrix.mul_apply]
  simpa only [matrixNorm_eq_norm_ofMatrix, h] using
    CStarMatrix.norm_mul_le (ofMatrix x) (ofMatrix y)

/-- The norm of a matrix over a C⋆-algebra with a single nonzero entry is the norm of that entry:
this is `matrixNorm_single` for the operator space structure of the algebra, in the simp normal
form of `matrixNorm_eq_norm_ofMatrix`. -/
@[simp]
theorem _root_.CStarMatrix.norm_ofMatrix_single [DecidableEq m] [DecidableEq n] (i : m) (j : n)
    (a : A) : ‖ofMatrix (single i j a)‖ = ‖a‖ :=
  (matrixNorm_eq_norm_ofMatrix _).symm.trans (matrixNorm_single i j a)

end CStarAlgebra

section Induced

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [OperatorSpace F]

/-- The operator space structure on `E` pulled back along a linear isometry `u : E → F` into an
operator space: the norm of a matrix `x` over `E` is the norm of its entrywise image under `u`. -/
@[instance_reducible]
noncomputable def induced (u : E →ₗᵢ[ℂ] F) : OperatorSpace E where
  finMatrixNorm m n x := finMatrixNorm m n (x.map u)
  finMatrixNorm_nonneg _ := finMatrixNorm_nonneg _
  finMatrixNorm_one_one x := by simp [finMatrixNorm_one_one]
  finMatrixNorm_fromBlocks_zero₁₂_zero₂₁ x y := by
    rw [← finMatrixNorm_fromBlocks_zero₁₂_zero₂₁, ← submatrix_map, fromBlocks_map,
      Matrix.map_zero _ (map_zero u), Matrix.map_zero _ (map_zero u)]
  finMatrixNorm_scalarMulMul_le α x β := by
    have h := map_scalarMulMul u.toLinearMap α x β
    rw [LinearIsometry.coe_toLinearMap] at h
    rw [h]
    exact finMatrixNorm_scalarMulMul_le _ _ _

/-- The matrix norms of the operator space structure pulled back along `u`. -/
theorem matrixNorm_induced (u : E →ₗᵢ[ℂ] F) (x : Matrix m n E) :
    letI := induced u; matrixNorm x = matrixNorm (x.map u) :=
  letI := induced u
  by
    rw [matrixNorm_def, matrixNorm_def (x.map u), submatrix_map]
    -- `finMatrixNorm` of `induced u` is by definition `finMatrixNorm` of the image under `u`.
    rfl

/-- A subspace of an operator space is an operator space for the restricted matrix norms. -/
noncomputable instance instSubmodule (V : Submodule ℂ F) : OperatorSpace V :=
  induced V.subtypeₗᵢ

/-- The norm of a matrix over a subspace `V` of an operator space is its norm over the ambient
space. -/
@[simp]
theorem matrixNorm_submodule {V : Submodule ℂ F} (x : Matrix m n V) :
    matrixNorm x = matrixNorm (x.map ((↑) : V → F)) :=
  matrixNorm_induced V.subtypeₗᵢ x

end Induced

section Maps

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [OperatorSpace F]

/-- A linear map is a complete isometry for the operator space structure it pulls back. -/
theorem isCompleteIsometry_induced {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E →ₗᵢ[ℂ] F) : letI := induced u; u.toLinearMap.IsCompleteIsometry :=
  letI := induced u
  LinearMap.isCompleteIsometry_def.2 fun _ _ x ↦ (matrixNorm_induced u x).symm

end Maps

end OperatorSpace

end TauCeti

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TauCeti.OperatorSpace E]

/-- The inclusion of a subspace of an operator space is a complete isometry. -/
@[simp, grind .]
theorem isCompleteIsometry_subtype (V : Submodule ℂ E) : V.subtype.IsCompleteIsometry :=
  LinearMap.isCompleteIsometry_def.2 fun _ _ x ↦ (TauCeti.OperatorSpace.matrixNorm_submodule x).symm

end Submodule

namespace LinearMap

open TauCeti.OperatorSpace

section CodRestrict

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TauCeti.OperatorSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TauCeti.OperatorSpace F]

/-- Restricting the codomain of a linear map to a subspace containing its range does not affect
complete contractivity. -/
@[simp]
theorem isCompleteContraction_codRestrict_iff {V : Submodule ℂ F} {u : E →ₗ[ℂ] F}
    (h : ∀ x, u x ∈ V) : (u.codRestrict V h).IsCompleteContraction ↔ u.IsCompleteContraction := by
  rw [← V.isCompleteIsometry_subtype.isCompleteContraction_comp_iff, subtype_comp_codRestrict]

/-- Restricting the codomain of a linear map to a subspace containing its range does not affect
complete isometry. -/
@[simp]
theorem isCompleteIsometry_codRestrict_iff {V : Submodule ℂ F} {u : E →ₗ[ℂ] F}
    (h : ∀ x, u x ∈ V) : (u.codRestrict V h).IsCompleteIsometry ↔ u.IsCompleteIsometry := by
  rw [← V.isCompleteIsometry_subtype.isCompleteIsometry_comp_iff, subtype_comp_codRestrict]

end CodRestrict

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Between C⋆-algebras, complete contractivity may be tested on the C⋆-norms of square
`CStarMatrix`. -/
theorem isCompleteContraction_iff_norm_map_le {u : A →ₗ[ℂ] B} :
    u.IsCompleteContraction ↔ ∀ (n : ℕ) (x : CStarMatrix (Fin n) (Fin n) A), ‖x.map u‖ ≤ ‖x‖ := by
  rw [isCompleteContraction_iff_square]
  exact ⟨fun h n x ↦ by simpa using h n (ofMatrix.symm x),
    fun h n x ↦ by simpa using h n (ofMatrix x)⟩

/-- Between C⋆-algebras, complete isometry may be tested on the C⋆-norms of square
`CStarMatrix`. -/
theorem isCompleteIsometry_iff_norm_map {u : A →ₗ[ℂ] B} :
    u.IsCompleteIsometry ↔ ∀ (n : ℕ) (x : CStarMatrix (Fin n) (Fin n) A), ‖x.map u‖ = ‖x‖ := by
  rw [isCompleteIsometry_iff_square]
  exact ⟨fun h n x ↦ by simpa using h n (ofMatrix.symm x),
    fun h n x ↦ by simpa using h n (ofMatrix x)⟩

/-- Between C⋆-algebras, being a complete quotient map may be tested on the open unit balls of
square `CStarMatrix`. -/
theorem isCompleteQuotient_iff_image_ball {u : A →ₗ[ℂ] B} : u.IsCompleteQuotient ↔ ∀ n : ℕ,
    (fun x : CStarMatrix (Fin n) (Fin n) A ↦ x.map u) '' Metric.ball 0 1 = Metric.ball 0 1 := by
  rw [isCompleteQuotient_iff_square]
  refine forall_congr' fun n ↦ ?_
  simp only [Set.ext_iff, Set.mem_image, Set.mem_ofPred_eq, mem_ball_zero_iff]
  refine ofMatrix.forall_congr fun {y} ↦ iff_congr (ofMatrix.exists_congr fun {x} ↦ ?_) (by simp)
  rw [matrixNorm_eq_norm_ofMatrix, ← ofMatrix_map, EmbeddingLike.apply_eq_iff_eq]

end LinearMap

namespace NonUnitalStarAlgHom

open TauCeti.OperatorSpace

variable {F A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- A star homomorphism of C⋆-algebras is a complete contraction. -/
@[grind .]
theorem isCompleteContraction (π : F) : (π : A →ₗ[ℂ] B).IsCompleteContraction :=
  LinearMap.isCompleteContraction_iff_norm_map_le.2 fun _ x ↦ by
    simpa using CStarMatrix.norm_map_le π x

/-- An injective star homomorphism of C⋆-algebras is a complete isometry: its matrix
amplifications are injective star homomorphisms, hence isometric. -/
theorem isCompleteIsometry (π : F) (hπ : Function.Injective π) :
    (π : A →ₗ[ℂ] B).IsCompleteIsometry :=
  LinearMap.isCompleteIsometry_iff_norm_map.2 fun _ x ↦ by
    simpa using CStarMatrix.norm_map_of_injective π hπ x

/-- **A surjective star homomorphism of C⋆-algebras is a complete quotient map.** Its
amplifications are surjective star homomorphisms, hence contractive, and every element of their
range has a preimage of the same norm. -/
theorem isCompleteQuotient (π : F) (hπ : Function.Surjective π) :
    (π : A →ₗ[ℂ] B).IsCompleteQuotient := by
  have hπₙ (n : ℕ) (x : CStarMatrix (Fin n) (Fin n) A) :
      CStarMatrix.mapₙₐ (NonUnitalStarAlgHom.ofClass π) x = x.map (π : A →ₗ[ℂ] B) := by simp
  refine .of_isCompleteContraction_of_exists_map_eq (isCompleteContraction π) fun n y hy ↦ ?_
  have hrange : ofMatrix y ∈
      Set.range (CStarMatrix.mapₙₐ (n := Fin n) (NonUnitalStarAlgHom.ofClass π)) :=
    ⟨ofMatrix fun i j ↦ (hπ (y i j)).choose, by
      ext i j
      rw [hπₙ, CStarMatrix.map_apply]
      exact (hπ (y i j)).choose_spec⟩
  obtain ⟨x, hxy, hxn⟩ := exists_apply_eq_norm_eq _ hrange
  refine ⟨ofMatrix.symm x, ?_, ?_⟩
  · rw [← EmbeddingLike.apply_eq_iff_eq ofMatrix, ofMatrix_map, Equiv.apply_symm_apply, ← hπₙ,
      hxy]
  · rwa [matrixNorm_eq_norm_ofMatrix, Equiv.apply_symm_apply, hxn, ← matrixNorm_eq_norm_ofMatrix]

end NonUnitalStarAlgHom
