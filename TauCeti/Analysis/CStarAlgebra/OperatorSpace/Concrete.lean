/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyBounded.Isometry
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Basic
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular

/-!
# Concrete operator spaces and complete isometries

A C⋆-algebra `A` is an operator space for the norms of `CStarMatrix m n A`, and every subspace of
an operator space is an operator space for the restricted matrix norms. In particular the
subspaces of a C⋆-algebra, for instance of `B(H)`, are operator spaces: these are the concrete
operator spaces.

A linear map between operator spaces is a **complete contraction** when it does not increase the
norms of matrices, applied entrywise, and a **complete isometry** when it preserves them. It is
enough to test square matrices, since a rectangular matrix can be completed by zeros to a square
one. So between C⋆-algebras these are the notions `LinearMap.IsCompleteContraction` and
`LinearMap.IsCompleteIsometry`, which are stated with square matrices.

## Main declarations

* `TauCeti.OperatorSpace.instCStarAlgebra`, `TauCeti.OperatorSpace.matrixNorm_eq_norm_ofMatrix`:
  the operator space structure of a C⋆-algebra.
* `TauCeti.OperatorSpace.induced`: the operator space structure pulled back along a linear
  isometry.
* `TauCeti.OperatorSpace.instSubmodule`, `TauCeti.OperatorSpace.matrixNorm_submodule`: subspaces
  of operator spaces.
* `TauCeti.OperatorSpace.IsCompleteContraction`, `TauCeti.OperatorSpace.IsCompleteIsometry`, with
  `isCompleteContraction_iff_square`, `isCompleteIsometry_iff_square` and the comparisons
  `isCompleteContraction_iff_linearMap`, `isCompleteIsometry_iff_linearMap` for C⋆-algebras.
* `TauCeti.OperatorSpace.isCompleteIsometry_subtype`: the inclusion of a subspace is a complete
  isometry.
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
    rw [← norm_toOneByOne (ι := Fin 1) (x 0 0)]
    congr 1
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  finMatrixNorm_fromBlocks x y := by
    rw [norm_ofMatrix_submatrix_equiv, norm_ofMatrix_fromBlocks_zero_zero]
  finMatrixNorm_scalarMulMul_le α x β := by exact norm_ofMatrix_scalarMulMul_le α x β

/-- The matrix norms of a C⋆-algebra are the operator norms of `CStarMatrix m n A`. -/
theorem matrixNorm_eq_norm_ofMatrix (x : Matrix m n A) : matrixNorm x = ‖ofMatrix x‖ :=
  (matrixNorm_def x).trans (norm_ofMatrix_submatrix_equiv x _ _)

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
  finMatrixNorm_fromBlocks x y := by
    rw [← finMatrixNorm_fromBlocks, ← submatrix_map, fromBlocks_map,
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
  (matrixNorm_def x).trans (matrixNorm_def (x.map u)).symm

/-- A subspace of an operator space is an operator space for the restricted matrix norms. -/
noncomputable instance instSubmodule (V : Submodule ℂ F) : OperatorSpace V :=
  induced V.subtypeₗᵢ

/-- The norm of a matrix over a subspace `V` of an operator space is its norm over the ambient
space. -/
theorem matrixNorm_submodule {V : Submodule ℂ F} (x : Matrix m n V) :
    matrixNorm x = matrixNorm (x.map ((↑) : V → F)) :=
  matrixNorm_induced V.subtypeₗᵢ x

end Induced

section Maps

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [OperatorSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [OperatorSpace G]

/-- A linear map between operator spaces is a **complete contraction** when, applied entrywise,
it does not increase the norm of any rectangular matrix. -/
def IsCompleteContraction (u : E →ₗ[ℂ] F) : Prop :=
  ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E), matrixNorm (x.map u) ≤ matrixNorm x

/-- A linear map between operator spaces is a **complete isometry** when, applied entrywise, it
preserves the norm of every rectangular matrix. -/
def IsCompleteIsometry (u : E →ₗ[ℂ] F) : Prop :=
  ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E), matrixNorm (x.map u) = matrixNorm x

theorem isCompleteContraction_def {u : E →ₗ[ℂ] F} : IsCompleteContraction u ↔
    ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E), matrixNorm (x.map u) ≤ matrixNorm x :=
  (Iff.rfl)

theorem isCompleteIsometry_def {u : E →ₗ[ℂ] F} : IsCompleteIsometry u ↔
    ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E), matrixNorm (x.map u) = matrixNorm x :=
  (Iff.rfl)

/-- A complete contraction does not increase the norms of matrices over any finite index
types. -/
theorem IsCompleteContraction.matrixNorm_map_le {u : E →ₗ[ℂ] F} (hu : IsCompleteContraction u)
    (x : Matrix m n E) : matrixNorm (x.map u) ≤ matrixNorm x := by
  simpa [← submatrix_map] using
    hu _ _ (x.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm)

/-- A complete isometry preserves the norms of matrices over any finite index types. -/
theorem IsCompleteIsometry.matrixNorm_map {u : E →ₗ[ℂ] F} (hu : IsCompleteIsometry u)
    (x : Matrix m n E) : matrixNorm (x.map u) = matrixNorm x := by
  simpa [← submatrix_map] using
    hu _ _ (x.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm)

/-- A complete contraction is contractive. -/
theorem IsCompleteContraction.norm_apply_le {u : E →ₗ[ℂ] F} (hu : IsCompleteContraction u)
    (a : E) : ‖u a‖ ≤ ‖a‖ := by
  simpa [matrixNorm_of_unique] using hu 1 1 (of fun _ _ ↦ a)

/-- A complete isometry is isometric. -/
theorem IsCompleteIsometry.norm_apply {u : E →ₗ[ℂ] F} (hu : IsCompleteIsometry u) (a : E) :
    ‖u a‖ = ‖a‖ := by
  simpa [matrixNorm_of_unique] using hu 1 1 (of fun _ _ ↦ a)

theorem IsCompleteIsometry.isCompleteContraction {u : E →ₗ[ℂ] F} (hu : IsCompleteIsometry u) :
    IsCompleteContraction u := fun m n x ↦ (hu m n x).le

theorem isCompleteIsometry_id : IsCompleteIsometry (LinearMap.id : E →ₗ[ℂ] E) :=
  fun m n x ↦ by simp

theorem isCompleteContraction_id : IsCompleteContraction (LinearMap.id : E →ₗ[ℂ] E) :=
  isCompleteIsometry_id.isCompleteContraction

theorem IsCompleteContraction.comp {v : F →ₗ[ℂ] G} {u : E →ₗ[ℂ] F}
    (hv : IsCompleteContraction v) (hu : IsCompleteContraction u) :
    IsCompleteContraction (v ∘ₗ u) := fun m n x ↦ by
  rw [LinearMap.coe_comp, ← Matrix.map_map]
  exact (hv m n _).trans (hu m n x)

theorem IsCompleteIsometry.comp {v : F →ₗ[ℂ] G} {u : E →ₗ[ℂ] F}
    (hv : IsCompleteIsometry v) (hu : IsCompleteIsometry u) :
    IsCompleteIsometry (v ∘ₗ u) := fun m n x ↦ by
  rw [LinearMap.coe_comp, ← Matrix.map_map]
  exact (hv m n _).trans (hu m n x)

/-- The inclusion of a subspace of an operator space is a complete isometry. -/
theorem isCompleteIsometry_subtype (V : Submodule ℂ E) : IsCompleteIsometry V.subtype :=
  fun _ _ x ↦ (matrixNorm_submodule x).symm

/-- A linear map is a complete isometry for the operator space structure it pulls back. -/
theorem isCompleteIsometry_induced {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E →ₗᵢ[ℂ] F) : letI := induced u; IsCompleteIsometry u.toLinearMap :=
  letI := induced u
  fun _ _ x ↦ (matrixNorm_induced u x).symm

/-- Completing a rectangular matrix by zeros to a square matrix preserves its norm. -/
private theorem matrixNorm_fromBlocks_zero (x : Matrix m n E) :
    matrixNorm (fromBlocks x 0 0 (0 : Matrix n m E)) = matrixNorm x := by
  simp

private theorem exists_square {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) :
    ∃ y : Matrix (Fin (m + n)) (Fin (m + n)) E, matrixNorm y = matrixNorm x ∧
      ∀ u : E →ₗ[ℂ] F, matrixNorm (y.map u) = matrixNorm (x.map u) := by
  refine ⟨(fromBlocks x 0 0 (0 : Matrix (Fin n) (Fin m) E)).submatrix finSumFinEquiv.symm
    ((finCongr (add_comm m n)).trans finSumFinEquiv.symm), ?_, fun u ↦ ?_⟩
  · rw [matrixNorm_submatrix_equiv, matrixNorm_fromBlocks_zero]
  · rw [← submatrix_map, matrixNorm_submatrix_equiv, fromBlocks_map]
    simp only [Matrix.map_zero _ (map_zero u), matrixNorm_fromBlocks_zero]

/-- Complete contractivity may be tested on square matrices. -/
theorem isCompleteContraction_iff_square {u : E →ₗ[ℂ] F} : IsCompleteContraction u ↔
    ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) E), matrixNorm (x.map u) ≤ matrixNorm x := by
  refine ⟨fun h n ↦ h n n, fun h m n x ↦ ?_⟩
  obtain ⟨y, hy, hyu⟩ := exists_square (F := F) x
  rw [← hy, ← hyu]
  exact h _ y

/-- Complete isometry may be tested on square matrices. -/
theorem isCompleteIsometry_iff_square {u : E →ₗ[ℂ] F} : IsCompleteIsometry u ↔
    ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) E), matrixNorm (x.map u) = matrixNorm x := by
  refine ⟨fun h n ↦ h n n, fun h m n x ↦ ?_⟩
  obtain ⟨y, hy, hyu⟩ := exists_square (F := F) x
  rw [← hy, ← hyu]
  exact h _ y

end Maps

section CStarMaps

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Between C⋆-algebras, complete contractions of operator spaces are complete contractions in
the sense of the C⋆-norms of `CStarMatrix`. -/
theorem isCompleteContraction_iff_linearMap {u : A →ₗ[ℂ] B} :
    IsCompleteContraction u ↔ u.IsCompleteContraction := by
  rw [isCompleteContraction_iff_square, LinearMap.isCompleteContraction_def]
  simp only [matrixNorm_eq_norm_ofMatrix]
  rfl

/-- Between C⋆-algebras, complete isometries of operator spaces are complete isometries in the
sense of the C⋆-norms of `CStarMatrix`. -/
theorem isCompleteIsometry_iff_linearMap {u : A →ₗ[ℂ] B} :
    IsCompleteIsometry u ↔ u.IsCompleteIsometry := by
  rw [isCompleteIsometry_iff_square, LinearMap.isCompleteIsometry_def]
  simp only [matrixNorm_eq_norm_ofMatrix]
  rfl

end CStarMaps

end OperatorSpace

end TauCeti
