/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Logic.Equiv.Fin.ProdFin
public import TauCeti.Logic.Equiv.Fin.Basic
import Mathlib.Data.Matrix.PEquiv

/-!
# Kronecker products with flattened finite indices

Compare differently grouped or ordered Kronecker products with single finite row and column
indices.

After flattening the row and column pairs via `finProdFinEquiv`, associativity and the unit
laws reindex along equalities of sizes. Swapping the factors permutes the entries via
`TauCeti.finMulCommEquiv`.
-/

public section

open scoped Kronecker

namespace Matrix

/-- The entrywise compatibility law of `Matrix.kroneckerMap_assoc`, transported to finite
indices through `finProdFinEquiv`. The output types may differ by an equivalence. -/
theorem reindex_finProdFinEquiv_kroneckerMap_assoc {α β γ δ ξ ω ω' : Type*}
    {m n l m' n' l' : ℕ} (f : α → β → γ) (g : γ → δ → ω) (f' : α → ξ → ω')
    (g' : β → δ → ξ) (A : Matrix (Fin m) (Fin m') α) (B : Matrix (Fin n) (Fin n') β)
    (C : Matrix (Fin l) (Fin l') δ) (φ : ω ≃ ω')
    (hφ : ∀ a b c, φ (g (f a b) c) = f' a (g' b c)) :
    reindex finProdFinEquiv finProdFinEquiv
        (kroneckerMap f' A (reindex finProdFinEquiv finProdFinEquiv (kroneckerMap g' B C))) =
      (reindex (finCongr (Nat.mul_assoc m n l)) (finCongr (Nat.mul_assoc m' n' l'))
        (reindex finProdFinEquiv finProdFinEquiv (kroneckerMap g
          (reindex finProdFinEquiv finProdFinEquiv (kroneckerMap f A B)) C))).map φ := by
  ext i j
  obtain ⟨⟨a, bc⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective bc
  obtain ⟨⟨a', bc'⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨b', c'⟩, rfl⟩ := finProdFinEquiv.surjective bc'
  simp only [map_apply, reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply,
    Fin.cast_mul_assoc_symm_finProdFinEquiv, Equiv.symm_apply_apply, kroneckerMap_apply, hφ]

/-- Scalar associativity transports `Matrix.kronecker_assoc'` to flattened finite indices. -/
theorem reindex_finProdFinEquiv_kronecker_assoc {α : Type*} [Semigroup α] {m n l m' n' l' : ℕ}
    (A : Matrix (Fin m) (Fin m') α) (B : Matrix (Fin n) (Fin n') α)
    (C : Matrix (Fin l) (Fin l') α) :
    reindex finProdFinEquiv finProdFinEquiv
        (A ⊗ₖ reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ C)) =
      reindex (finCongr (Nat.mul_assoc m n l)) (finCongr (Nat.mul_assoc m' n' l'))
        (reindex finProdFinEquiv finProdFinEquiv
          (reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) ⊗ₖ C)) := by
  simpa only [Equiv.coe_refl, Matrix.map_id] using
    reindex_finProdFinEquiv_kroneckerMap_assoc (· * ·) (· * ·) (· * ·) (· * ·)
      A B C (Equiv.refl α) mul_assoc

/-- A singleton left factor acts entrywise by fixing its argument in `f`. -/
theorem reindex_finProdFinEquiv_kroneckerMap_singleton_left {α β γ : Type*}
    {n n' : ℕ} (f : α → β → γ) (U : Matrix (Fin 1) (Fin 1) α) (B : Matrix (Fin n) (Fin n') β) :
    reindex (finCongr (Nat.one_mul n)) (finCongr (Nat.one_mul n'))
      (reindex finProdFinEquiv finProdFinEquiv (kroneckerMap f U B)) =
        B.map (f (U 0 0)) := by
  ext i j
  simp only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_one_mul_symm,
    Equiv.symm_apply_apply, kroneckerMap_apply, map_apply]

/-- A singleton identity on the left leaves the matrix unchanged. -/
theorem reindex_finProdFinEquiv_one_kronecker {α : Type*} [Mul α] [One α] [Zero α]
    [h : Std.LawfulLeftIdentity (· * · : α → α → α) 1]
    {n n' : ℕ} (B : Matrix (Fin n) (Fin n') α) :
    reindex (finCongr (Nat.one_mul n)) (finCongr (Nat.one_mul n'))
      (reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin 1) (Fin 1) α) ⊗ₖ B)) = B := by
  rw [reindex_finProdFinEquiv_kroneckerMap_singleton_left, one_apply_eq]
  exact Matrix.ext fun i j ↦ h.left_id (B i j)

/-- A singleton right factor acts entrywise by fixing its argument in `f`. -/
theorem reindex_finProdFinEquiv_kroneckerMap_singleton_right {α β γ : Type*}
    {n n' : ℕ} (f : α → β → γ) (A : Matrix (Fin n) (Fin n') α) (U : Matrix (Fin 1) (Fin 1) β) :
    reindex (finCongr (Nat.mul_one n)) (finCongr (Nat.mul_one n'))
      (reindex finProdFinEquiv finProdFinEquiv (kroneckerMap f A U)) =
        A.map (fun a ↦ f a (U 0 0)) := by
  ext i j
  simp only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_mul_one_symm,
    Equiv.symm_apply_apply, kroneckerMap_apply, map_apply]

/-- A singleton identity on the right leaves the matrix unchanged. -/
theorem reindex_finProdFinEquiv_kronecker_one {α : Type*} [Mul α] [One α] [Zero α]
    [h : Std.LawfulRightIdentity (· * · : α → α → α) 1]
    {n n' : ℕ} (A : Matrix (Fin n) (Fin n') α) :
    reindex (finCongr (Nat.mul_one n)) (finCongr (Nat.mul_one n'))
      (reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) α))) = A := by
  rw [reindex_finProdFinEquiv_kroneckerMap_singleton_right, one_apply_eq]
  exact Matrix.ext fun i j ↦ h.right_id (A i j)

/-- Swapping index pairs reverses the arguments of the entry map. -/
theorem reindex_finProdFinEquiv_kroneckerMap_swap {α β γ : Type*} {m n m' n' : ℕ}
    (f : α → β → γ) (A : Matrix (Fin m) (Fin m') α) (B : Matrix (Fin n) (Fin n') β) :
    reindex (TauCeti.finMulCommEquiv : Fin (m * n) ≃ Fin (n * m))
      (TauCeti.finMulCommEquiv : Fin (m' * n') ≃ Fin (n' * m'))
      (reindex finProdFinEquiv finProdFinEquiv (kroneckerMap f A B)) =
      reindex finProdFinEquiv finProdFinEquiv (kroneckerMap (fun b a ↦ f a b) B A) := by
  ext i j
  obtain ⟨⟨b, a⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b', a'⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [reindex_apply, submatrix_apply, TauCeti.finMulCommEquiv_symm,
    Fin.finMulCommEquiv_finProdFinEquiv, Equiv.symm_apply_apply, kroneckerMap_apply]

/-- For commutative multiplication the permutation exchanges the Kronecker factors. -/
theorem reindex_finProdFinEquiv_kronecker_comm {α : Type*} [CommMagma α] {m n m' n' : ℕ}
    (A : Matrix (Fin m) (Fin m') α) (B : Matrix (Fin n) (Fin n') α) :
    reindex (TauCeti.finMulCommEquiv : Fin (m * n) ≃ Fin (n * m))
      (TauCeti.finMulCommEquiv : Fin (m' * n') ≃ Fin (n' * m'))
      (reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)) =
      reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ A) := by
  simpa only [show (fun b a : α ↦ a * b) = (· * ·) from funext fun _ ↦ funext fun _ ↦
    mul_comm _ _] using reindex_finProdFinEquiv_kroneckerMap_swap (· * ·) A B

variable {K : Type*} [Semiring K]

theorem submatrix_one_mul_submatrix_one_of_equiv {m n l : Type*}
    [Fintype n] [DecidableEq m] [DecidableEq n] (e₁ : m ≃ n) (e₂ : n ≃ l) :
    (1 : Matrix n n K).submatrix e₂.symm id *
      (1 : Matrix m m K).submatrix e₁.symm id =
      (1 : Matrix m m K).submatrix (e₁.trans e₂).symm id := by
  simp only [← PEquiv.toMatrix_toPEquiv_eq]
  exact (PEquiv.toMatrix_trans e₂.symm.toPEquiv e₁.symm.toPEquiv).symm

theorem reindex_perm_kronecker {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((1 : Matrix (Fin m₁) (Fin m₁) K).submatrix e₁.symm id ⊗ₖ
        (1 : Matrix (Fin m₂) (Fin m₂) K).submatrix e₂.symm id) =
      (1 : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) K).submatrix (Fin.flatProd e₁ e₂).symm id := by
  ext i j
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, id_eq, Matrix.one_apply, Fin.flatProd, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_symm,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem submatrix_one_mul_eq_reindex_mul_submatrix_one {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [Fintype m₂] [DecidableEq n₁] [DecidableEq m₁]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (M : Matrix n₁ m₁ K) :
    (1 : Matrix n₁ n₁ K).submatrix e₂.symm id * M =
      Matrix.reindex e₂ e₁ M * (1 : Matrix m₁ m₁ K).submatrix e₁.symm id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
    Matrix.reindex_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single (e₁ j) (fun x _ hx ↦ ite_eq_right fun h ↦ hx (by simp [← h])) (by simp)]
  simp

end Matrix
