/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.Algebra.Lie.Orthogonal.Basic
import TauCeti.Algebra.Lie.Orthogonal.TypeD.Basic
import TauCeti.Data.Matrix.Block

/-!
# Basic lemmas for the split odd orthogonal Lie algebra

This file records the membership criteria, block maps, and entry relations for Mathlib's split
type-`B` Lie algebra, indexed by `Unit ⊕ ι ⊕ ι`. They do not depend on a choice of Cartan
subalgebra or root system. The isotropic entry relations are the type-`B` counterparts of the
type-`D` relations `LieAlgebra.Orthogonal.typeD.apply_inr_inr`,
`LieAlgebra.Orthogonal.typeD.apply_inl_inr` and `LieAlgebra.Orthogonal.typeD.apply_inr_inl`.

## Main results

* `LieAlgebra.Orthogonal.typeB.mem_iff` and `Matrix.fromBlocks_mem_typeB_iff`:
  characterizations of membership in the split type-`B` Lie algebra as a matrix equation and by
  anisotropic/isotropic blocks.
* `LieAlgebra.Orthogonal.typeB.ofTypeD` and `LieAlgebra.Orthogonal.typeB.toTypeD`:
  the Lie algebra embedding by zero extension and the linear projection of the even orthogonal
  block.
* `LieAlgebra.Orthogonal.typeB.apply_inl_inl`: the anisotropic diagonal entry vanishes when `2`
  is regular.
* `LieAlgebra.Orthogonal.typeB.apply_inr_inl_inl` and
  `LieAlgebra.Orthogonal.typeB.apply_inr_inr_inl`: the anisotropic column is determined by the
  anisotropic row.
* `LieAlgebra.Orthogonal.typeB.apply_inr_inl_inr_inr` and
  `LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inl`: the two off-diagonal isotropic blocks are
  skew-symmetric.
* `LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inr`: the lower-right isotropic block is the
  negative transpose of the upper-left one.
-/

public section

namespace LieAlgebra.Orthogonal.typeB

open Matrix

variable {R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]

section Membership

/-- A matrix lies in the split type-`B` Lie algebra exactly when it satisfies the skew-adjointness
equation `Aᵀ * JB = JB * (-A)` for the split odd orthogonal form. -/
theorem mem_iff (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) :
    A ∈ typeB ι R ↔ Aᵀ * JB ι R = JB ι R * (-A) := by
  rw [typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]

/-- A block matrix `[[a, b], [c, d]]` lies in the split type-`B` Lie algebra if and only if
`4 • a = 0`, the anisotropic column satisfies `c = -(2 • (JD * bᵀ))`, and the isotropic block `d`
lies in the split type-`D` Lie algebra. -/
theorem _root_.Matrix.fromBlocks_mem_typeB_iff {a : Matrix Unit Unit R} {b : Matrix Unit (ι ⊕ ι) R}
    {c : Matrix (ι ⊕ ι) Unit R} {d : Matrix (ι ⊕ ι) (ι ⊕ ι) R} :
    fromBlocks a b c d ∈ typeB ι R ↔
      (4 : R) • a = 0 ∧ c = -((2 : R) • (JD ι R * bᵀ)) ∧ d ∈ typeD ι R := by
  have ha_symm : aᵀ = a := by
    ext ⟨⟩ ⟨⟩
    rfl
  rw [mem_iff]
  simp only [JB, fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero, fromBlocks_inj, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, ha_symm, smul_neg, typeD, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  have ha_iff : (2 : R) • a = -((2 : R) • a) ↔ (4 : R) • a = 0 := by
    rw [eq_neg_iff_add_eq_zero, ← add_smul]
    norm_num
  rw [ha_iff]
  constructor
  · rintro ⟨ha, -, h21, hd⟩
    refine ⟨ha, ?_, hd⟩
    have hc := congrArg (JD ι R * ·) h21
    simp only [← Matrix.mul_assoc, JD_mul_JD, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_smul] at hc
    exact neg_eq_iff_eq_neg.mp hc.symm
  · rintro ⟨ha, rfl, hd⟩
    refine ⟨ha, ?_, ?_, hd⟩
    · simp only [transpose_neg, transpose_smul, transpose_mul, transpose_transpose, isSymm_JD.eq,
        Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc, JD_mul_JD, Matrix.mul_one]
    · simp only [neg_neg, Matrix.mul_smul, ← Matrix.mul_assoc, JD_mul_JD, Matrix.one_mul]

end Membership

section TypeDBlock

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Embed a type-`D` matrix into the split type-`B` Lie algebra by zero on the anisotropic row and
column. -/
def ofTypeD : typeD ι R →ₗ⁅R⁆ typeB ι R where
  toFun X := ⟨fromBlocks 0 0 0 (X : Matrix (ι ⊕ ι) (ι ⊕ ι) R),
    fromBlocks_mem_typeB_iff.mpr ⟨by simp, by simp, X.property⟩⟩
  map_add' X Y := by
    apply Subtype.ext
    simp only [AddMemClass.coe_add, fromBlocks_add, add_zero]
  map_smul' c X := by
    apply Subtype.ext
    simp only [SetLike.val_smul, fromBlocks_smul, smul_zero, RingHom.id_apply]
  map_lie' {X Y} := by
    apply Subtype.ext
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.fromBlocks_mul_sub_mul,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, sub_self]

/-- The isotropic block of a native type-`B` matrix. -/
def toTypeD : typeB ι R →ₗ[R] typeD ι R :=
  (Matrix.submatrixLinearMap R Sum.inr Sum.inr).restrict (p := (typeB ι R).toSubmodule)
    (q := (typeD ι R).toSubmodule) fun X hX => by
      have hsub : Matrix.submatrixLinearMap R Sum.inr Sum.inr X = X.toBlocks₂₂ := by
        ext i j
        simp [toBlocks₂₂]
      rw [hsub]
      exact (fromBlocks_mem_typeB_iff.mp (by rw [fromBlocks_toBlocks]; exact hX)).2.2

/-- Zero extension has a zero anisotropic row and column. -/
@[simp]
theorem coe_ofTypeD (X : typeD ι R) :
    (ofTypeD X : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) =
      fromBlocks 0 0 0 (X : Matrix (ι ⊕ ι) (ι ⊕ ι) R) := (rfl)

/-- The underlying matrix of the isotropic projection. -/
@[simp]
theorem coe_toTypeD (X : typeB ι R) :
    (toTypeD X : Matrix (ι ⊕ ι) (ι ⊕ ι) R) =
      (X : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R).toBlocks₂₂ := by
  ext i j
  rw [toTypeD, LinearMap.restrict_apply]
  simp [toBlocks₂₂]

/-- Projection recovers a zero-extended type-`D` matrix. -/
@[simp]
theorem toTypeD_ofTypeD (X : typeD ι R) : toTypeD (ofTypeD X) = X := by
  apply Subtype.ext
  rw [coe_toTypeD, coe_ofTypeD, toBlocks_fromBlocks₂₂]

/-- Zero extension from type `D` into type `B` is injective. -/
theorem ofTypeD_injective : Function.Injective (ofTypeD (R := R) (ι := ι)) :=
  Function.LeftInverse.injective toTypeD_ofTypeD

/-- The isotropic block projection from type `B` to type `D` is surjective. -/
theorem toTypeD_surjective : Function.Surjective (toTypeD (R := R) (ι := ι)) :=
  Function.RightInverse.surjective toTypeD_ofTypeD

end TypeDBlock

section EntryRelations

/-- In a type-`B` matrix, the anisotropic diagonal entry vanishes when `2` is regular. -/
theorem apply_inl_inl (A : typeB ι R) (h2 : IsRegular (2 : R)) (u v : Unit) :
    (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) (.inl u) (.inl v) = 0 := by
  have h := congrFun (congrFun
    (fromBlocks_mem_typeB_iff.mp (by rw [fromBlocks_toBlocks]; exact A.property)).1 u) v
  simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, toBlocks₁₁, Matrix.of_apply] at h
  have h22 : (2 : R) * 2 = 4 := by norm_num
  have h4 : IsRegular (4 : R) := by simpa only [h22] using h2.mul h2
  exact h4.left.mul_left_eq_zero_iff.mp h

/-- In a type-`B` matrix, the anisotropic column at the first isotropic half is determined by the
anisotropic row at the second. -/
@[simp]
theorem apply_inr_inl_inl (A : typeB ι R) (i : ι) (u : Unit) :
    (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) (.inr (.inl i)) (.inl u) =
      -(2 * (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) (.inl u) (.inr (.inr i))) := by
  have h := congrFun (congrFun
    (fromBlocks_mem_typeB_iff.mp (by rw [fromBlocks_toBlocks]; exact A.property)).2.1 (.inl i)) u
  simpa [toBlocks₂₁, toBlocks₁₂, JD, Matrix.mul_apply, Matrix.one_apply] using h

/-- In a type-`B` matrix, the anisotropic column at the second isotropic half is determined by the
anisotropic row at the first. -/
@[simp]
theorem apply_inr_inr_inl (A : typeB ι R) (i : ι) (u : Unit) :
    (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) (.inr (.inr i)) (.inl u) =
      -(2 * (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) (.inl u) (.inr (.inl i))) := by
  have h := congrFun (congrFun
    (fromBlocks_mem_typeB_iff.mp (by rw [fromBlocks_toBlocks]; exact A.property)).2.1 (.inr i)) u
  simpa [toBlocks₂₁, toBlocks₁₂, JD, Matrix.mul_apply, Matrix.one_apply] using h

/-- In a type-`B` matrix, the upper-right isotropic block is skew-symmetric. -/
theorem apply_inr_inl_inr_inr (A : typeB ι R) (i j : ι) :
    (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) (.inr (.inl i)) (.inr (.inr j)) =
      -(A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) (.inr (.inl j)) (.inr (.inr i)) := by
  simpa only [coe_toTypeD, toBlocks₂₂, of_apply] using typeD.apply_inl_inr (toTypeD A) i j

/-- In a type-`B` matrix, the lower-left isotropic block is skew-symmetric. -/
theorem apply_inr_inr_inr_inl (A : typeB ι R) (i j : ι) :
    (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) (.inr (.inr i)) (.inr (.inl j)) =
      -(A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) (.inr (.inr j)) (.inr (.inl i)) := by
  simpa only [coe_toTypeD, toBlocks₂₂, of_apply] using typeD.apply_inr_inl (toTypeD A) i j

/-- In a type-`B` matrix, the lower-right isotropic block is the negative transpose of the
upper-left one. -/
@[simp]
theorem apply_inr_inr_inr_inr (A : typeB ι R) (i j : ι) :
    (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) (.inr (.inr i)) (.inr (.inr j)) =
      -(A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) R) (.inr (.inl j)) (.inr (.inl i)) := by
  simpa only [coe_toTypeD, toBlocks₂₂, of_apply] using typeD.apply_inr_inr (toTypeD A) i j

end EntryRelations

end LieAlgebra.Orthogonal.typeB
