/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Basic

/-!
# Complete contractions and complete isometries

A linear map between operator spaces is a **complete contraction** when it does not increase the
norms of matrices, applied entrywise, and a **complete isometry** when it preserves them. It is
enough to test square matrices, since a rectangular matrix can be completed by zeros to a square
one.

A C⋆-algebra is an operator space (`TauCeti.OperatorSpace.instCStarAlgebra`), so these are also
the complete contractions and complete isometries between C⋆-algebras; there they are tested on
the C⋆-norms of `CStarMatrix` (`LinearMap.isCompleteContraction_iff_norm_map_le`).

## Main declarations

* `LinearMap.IsCompleteContraction`, `LinearMap.IsCompleteIsometry`.
* `LinearMap.IsCompleteContraction.matrixNorm_map_le`,
  `LinearMap.IsCompleteIsometry.matrixNorm_map`: the defining bounds for matrices over any finite
  index types; `norm_apply_le`, `norm_apply` and `LinearMap.IsCompleteIsometry.isometry` give the
  level-one consequences.
* `LinearMap.IsCompleteContraction.comp`, `LinearMap.IsCompleteIsometry.comp`: both classes are
  closed under composition and contain the identity.
* `LinearMap.isCompleteContraction_iff_square`, `LinearMap.isCompleteIsometry_iff_square`: it is
  enough to test square matrices.

## References

* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003, §1.1 and §2.2.
* E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Math. Soc. Monographs 23, Oxford
  University Press, 2000, Chapter 2.
-/

public section

open Matrix TauCeti.OperatorSpace

namespace LinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TauCeti.OperatorSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TauCeti.OperatorSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [TauCeti.OperatorSpace G]
  {m n : Type*} [Fintype m] [Fintype n]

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
  simpa using hu 1 1 (of fun _ _ ↦ a)

/-- A complete isometry is isometric. -/
theorem IsCompleteIsometry.norm_apply {u : E →ₗ[ℂ] F} (hu : IsCompleteIsometry u) (a : E) :
    ‖u a‖ = ‖a‖ := by
  simpa using hu 1 1 (of fun _ _ ↦ a)

/-- A complete isometry is an isometry. -/
theorem IsCompleteIsometry.isometry {u : E →ₗ[ℂ] F} (hu : IsCompleteIsometry u) : Isometry u :=
  AddMonoidHomClass.isometry_of_norm u hu.norm_apply

/-- A complete isometry is a complete contraction. -/
@[grind →]
theorem IsCompleteIsometry.isCompleteContraction {u : E →ₗ[ℂ] F} (hu : IsCompleteIsometry u) :
    IsCompleteContraction u := fun m n x ↦ (hu m n x).le

/-- The identity map is a complete isometry. -/
@[simp, grind .]
theorem isCompleteIsometry_id : IsCompleteIsometry (LinearMap.id : E →ₗ[ℂ] E) :=
  fun m n x ↦ by simp

/-- The identity map is a complete contraction. -/
@[simp, grind .]
theorem isCompleteContraction_id : IsCompleteContraction (LinearMap.id : E →ₗ[ℂ] E) :=
  isCompleteIsometry_id.isCompleteContraction

/-- The composite of complete contractions is a complete contraction. -/
@[grind ←]
theorem IsCompleteContraction.comp {v : F →ₗ[ℂ] G} {u : E →ₗ[ℂ] F}
    (hv : IsCompleteContraction v) (hu : IsCompleteContraction u) :
    IsCompleteContraction (v ∘ₗ u) := fun m n x ↦ by
  rw [coe_comp, ← Matrix.map_map]
  exact (hv m n _).trans (hu m n x)

/-- The composite of complete isometries is a complete isometry. -/
@[grind ←]
theorem IsCompleteIsometry.comp {v : F →ₗ[ℂ] G} {u : E →ₗ[ℂ] F}
    (hv : IsCompleteIsometry v) (hu : IsCompleteIsometry u) :
    IsCompleteIsometry (v ∘ₗ u) := fun m n x ↦ by
  rw [coe_comp, ← Matrix.map_map]
  exact (hv m n _).trans (hu m n x)

/-- Completing a rectangular matrix by zeros gives a square matrix with the same norm, also after
applying any linear map entrywise. -/
private theorem exists_square {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) :
    ∃ y : Matrix (Fin (m + n)) (Fin (m + n)) E, matrixNorm y = matrixNorm x ∧
      ∀ u : E →ₗ[ℂ] F, matrixNorm (y.map u) = matrixNorm (x.map u) := by
  refine ⟨(fromBlocks x 0 0 (0 : Matrix (Fin n) (Fin m) E)).submatrix finSumFinEquiv.symm
    ((finCongr (add_comm m n)).trans finSumFinEquiv.symm), ?_, fun u ↦ ?_⟩
  · rw [matrixNorm_submatrix_equiv]
    simp
  · rw [← submatrix_map, matrixNorm_submatrix_equiv, fromBlocks_map]
    simp [Matrix.map_zero _ (map_zero u)]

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

end LinearMap
