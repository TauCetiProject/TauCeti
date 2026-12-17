/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Matrices with prescribed row and column subspaces

Matrices with columns in `S` and rows in `T` form a submodule. Over a field,
if `T` is finite-dimensional, this submodule is linearly equivalent to `S ⊗[K] T`.
This describes the matrix space of the complete bipartite Tanner code.

## Main results

* `Submodule.rowColumnSubmodule`: the submodule given by the row and column conditions.
* `Submodule.tensorProductRowColumnEquiv`: the linear equivalence from the tensor product.
* `Submodule.finrank_rowColumnSubmodule`: the finite-rank formula for this submodule.

## References

* `TensorProduct.equivFinsuppOfBasisRight` gives coordinates in a basis of the right factor.
* `Module.Basis.sum_repr` reconstructs each row from its coordinates.
* `Module.finrank_tensorProduct` gives the finite rank of the tensor product.
-/

public section

open Module Matrix
open scoped BigOperators TensorProduct Matrix

namespace Submodule

variable {K m n : Type*}

section Semiring

variable [Semiring K] {M : Type*} [AddCommMonoid M] [Module K M]

/-- The submodule of matrices with columns in `S` and rows in `T`. -/
def rowColumnSubmodule (S : Submodule K (m → M)) (T : Submodule K (n → M)) :
    Submodule K (Matrix m n M) where
  carrier := {A | (∀ j, (fun i => A i j) ∈ S) ∧ ∀ i, A i ∈ T}
  add_mem' := by
    rintro A B ⟨hAc, hAr⟩ ⟨hBc, hBr⟩
    exact ⟨fun j => S.add_mem (hAc j) (hBc j), fun i => T.add_mem (hAr i) (hBr i)⟩
  zero_mem' := by
    constructor
    · intro j
      have h : (fun i => (0 : Matrix m n M) i j) = (0 : m → M) := by
        funext i
        exact Matrix.zero_apply i j
      rw [h]
      exact S.zero_mem
    · intro i
      have h : (0 : Matrix m n M) i = 0 := by
        funext j
        exact Matrix.zero_apply i j
      rw [h]
      exact T.zero_mem
  smul_mem' := by
    rintro c A ⟨hc, hr⟩
    exact ⟨fun j => S.smul_mem c (hc j), fun i => T.smul_mem c (hr i)⟩

/-- Membership means that every column lies in `S` and every row lies in `T`. -/
@[simp] theorem mem_rowColumnSubmodule_iff
    (S : Submodule K (m → M)) (T : Submodule K (n → M)) (A : Matrix m n M) :
    A ∈ S.rowColumnSubmodule T ↔ (∀ j, (fun i => A i j) ∈ S) ∧ ∀ i, A i ∈ T :=
  Iff.rfl

end Semiring

variable [Field K]

/-- Assemble a matrix by multiplying the coordinate columns by the matrix of basis rows. -/
private noncomputable def rowColumnBasisMap {ι : Type*} [Fintype ι]
    (S : Submodule K (m → K)) {T : Submodule K (n → K)} (b : Basis ι K T) :
    (ι → S) →ₗ[K] rowColumnSubmodule S T := by
  let B : Matrix ι n K := Matrix.of fun k => (b k).val
  let C := (Matrix.colLinearEquiv m ι K K).symm.toLinearMap.comp (S.subtype.compLeft ι)
  refine ((mulRightLinearMap m K B).comp C).codRestrict (S.rowColumnSubmodule T) ?_
  intro f
  simp only [LinearMap.comp_apply, mulRightLinearMap_apply, mem_rowColumnSubmodule_iff]
  constructor
  · intro j
    rw [← Matrix.col_apply', Matrix.col_mul_eq_mulVec_col, ← Matrix.vecMul_transpose,
      Matrix.vecMul_eq_sum]
    exact S.sum_mem fun k _ => S.smul_mem (B.col j k) (f k).property
  · intro i
    have hr : (C f * B).row i ∈ T := by
      rw [Matrix.row_mul_eq_vecMul_row, Matrix.vecMul_eq_sum]
      exact T.sum_mem fun k _ => T.smul_mem ((C f).row i k) (b k).property
    simpa only [Matrix.row_apply'] using hr

/-- The assembled row is the product of its coordinate vector and the basis matrix. -/
private theorem rowColumnBasisMap_row {ι : Type*} [Fintype ι]
    (S : Submodule K (m → K)) {T : Submodule K (n → K)} (b : Basis ι K T)
    (f : ι → S) (i : m) :
    (rowColumnBasisMap S b f).val.row i =
      (fun k => (f k).val i) ᵥ* Matrix.of (fun k => (b k).val) := by
  simp only [rowColumnBasisMap, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    mulRightLinearMap_apply, Matrix.row_mul_eq_vecMul_row]
  rfl

/-- An entry of the assembled matrix is the corresponding row basis sum. -/
private theorem rowColumnBasisMap_apply {ι : Type*} [Fintype ι]
    (S : Submodule K (m → K)) {T : Submodule K (n → K)} (b : Basis ι K T)
    (f : ι → S) (i : m) (j : n) :
    (rowColumnBasisMap S b f).val i j = ∑ k, (f k).val i * (b k).val j := by
  have h := congrFun (rowColumnBasisMap_row S b f i) j
  simpa only [Matrix.row_apply, Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.of_apply] using h

/-- Evaluation on the ambient coordinates spans the dual of a finite-dimensional submodule. -/
private theorem span_rowEvaluations (T : Submodule K (n → K)) [FiniteDimensional K T] :
    span K (Set.range fun j : n => (LinearMap.proj j).comp T.subtype) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro t ht
  classical
  by_contra! h
  apply ht
  apply Subtype.ext
  funext j
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply,
    Submodule.coe_zero, Pi.zero_apply] using h _ ⟨j, rfl⟩

/-- Applying a row functional to all rows gives a column in `S`. -/
private theorem rowFunctional_mem {S : Submodule K (m → K)} {T : Submodule K (n → K)}
    [FiniteDimensional K T] (A : rowColumnSubmodule S T) (φ : T →ₗ[K] K) :
    (fun i => φ ⟨A.val i, A.property.right i⟩) ∈ S := by
  have hφ : φ ∈ span K (Set.range fun j : n => (LinearMap.proj j).comp T.subtype) := by
    rw [span_rowEvaluations T]
    exact mem_top
  induction hφ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨j, rfl⟩ := hψ
    simpa only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
      using A.property.left j
  | zero => exact S.zero_mem
  | add ψ χ _ _ hψ hχ => exact S.add_mem hψ hχ
  | smul a ψ _ hψ => exact S.smul_mem a hψ

/-- Each constrained matrix has a unique family of columns of row coordinates. -/
private theorem rowColumnBasisMap_bijective {ι : Type*} [Fintype ι]
    (S : Submodule K (m → K)) {T : Submodule K (n → K)} [FiniteDimensional K T]
    (b : Basis ι K T) : Function.Bijective (rowColumnBasisMap S b) := by
  constructor
  · intro f g h
    let B : Matrix ι n K := Matrix.of fun k => (b k).val
    have hB : Function.Injective B.vecMul := by
      apply Matrix.vecMul_injective_iff.mpr
      exact b.linearIndependent.map' T.subtype (Submodule.ker_subtype T)
    funext k
    apply Subtype.ext
    funext i
    have hrow := congrArg (fun A : rowColumnSubmodule S T => A.val.row i) h
    rw [rowColumnBasisMap_row, rowColumnBasisMap_row] at hrow
    exact congrFun (hB hrow) k
  · intro A
    let r (i : m) : T := ⟨A.val i, A.property.right i⟩
    refine ⟨fun k => ⟨fun i => b.coord k (r i), rowFunctional_mem A (b.coord k)⟩, ?_⟩
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    rw [rowColumnBasisMap_apply]
    have h := congrArg (fun v : T => v.val j) (b.sum_repr (r i))
    simpa only [Basis.coord_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using h

/-- The tensor product of `S` and `T` is linearly equivalent to the constrained matrix space. -/
noncomputable def tensorProductRowColumnEquiv
    (S : Submodule K (m → K)) (T : Submodule K (n → K)) [FiniteDimensional K T] :
    (S ⊗[K] T) ≃ₗ[K] rowColumnSubmodule S T := by
  classical
  let b := finBasis K T
  exact (TensorProduct.equivFinsuppOfBasisRight b).trans
    ((Finsupp.linearEquivFunOnFinite K S _).trans
      (LinearEquiv.ofBijective (rowColumnBasisMap S b) (rowColumnBasisMap_bijective S b)))

/-- The entry of the matrix of a pure tensor is the product of the two vector entries. -/
@[simp] theorem tensorProductRowColumnEquiv_tmul_apply
    (S : Submodule K (m → K)) (T : Submodule K (n → K)) [FiniteDimensional K T]
    (s : S) (t : T) (i : m) (j : n) :
    (S.tensorProductRowColumnEquiv T (s ⊗ₜ[K] t)).val i j = s.val i * t.val j := by
  classical
  simp only [tensorProductRowColumnEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    Finsupp.linearEquivFunOnFinite_apply, rowColumnBasisMap_apply,
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  let b := finBasis K T
  have hsum : (∑ k, b.repr t k * (b k).val j) = t.val j := by
    have h := congrArg (fun v : T => v.val j) (b.sum_repr t)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using h
  calc
    _ = ∑ k, s.val i * (b.repr t k * (b k).val j) := by
      apply Finset.sum_congr rfl
      intro k _
      ac_rfl
    _ = s.val i * t.val j := by rw [← Finset.mul_sum, hsum]

/-- The finite rank of the constrained matrix space is the product of the two finite ranks. -/
theorem finrank_rowColumnSubmodule
    (S : Submodule K (m → K)) (T : Submodule K (n → K)) [FiniteDimensional K T] :
    finrank K (rowColumnSubmodule S T) = finrank K S * finrank K T :=
  (tensorProductRowColumnEquiv S T).finrank_eq.symm.trans Module.finrank_tensorProduct

end Submodule
