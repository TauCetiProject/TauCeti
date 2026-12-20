/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Laurent
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Fin
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Reindexing finite Laurent matrix products

The product equivalence flattens pairs of matrix indices. These lemmas describe
how flattening interacts with convolution, permutation matrices, and Kronecker products.
-/

public noncomputable section

open scoped Kronecker
open TauCeti

namespace Matrix.Laurent

variable {K : Type*} [CommRing K]

theorem perm_mul_perm {m n l : ℕ} (e₁ : Fin m ≃ Fin n) (e₂ : Fin n ≃ Fin l) :
    (1 : Matrix (Fin n) (Fin n) K).submatrix e₂.symm id *
      (1 : Matrix (Fin m) (Fin m) K).submatrix e₁.symm id =
      (1 : Matrix (Fin m) (Fin m) K).submatrix (e₁.trans e₂).symm id := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]

/-- Product of two equivalences in flattened coordinates. -/
abbrev flatProd {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    Fin (m₁ * m₂) ≃ Fin (n₁ * n₂) :=
  finProdFinEquiv.symm.trans ((e₁.prodCongr e₂).trans finProdFinEquiv)

theorem reindex_perm_kronecker {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((1 : Matrix (Fin m₁) (Fin m₁) K).submatrix e₁.symm id ⊗ₖ
        (1 : Matrix (Fin m₂) (Fin m₂) K).submatrix e₂.symm id) =
      (1 : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) K).submatrix (flatProd e₁ e₂).symm id := by
  ext i j
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, id_eq, Matrix.one_apply, flatProd, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_symm,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem perm_mul_eq_reindex_mul_perm {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂) (M : Matrix (Fin n₁) (Fin m₁) K) :
    (1 : Matrix (Fin n₁) (Fin n₁) K).submatrix e₂.symm id * M =
      Matrix.reindex e₂ e₁ M * (1 : Matrix (Fin m₁) (Fin m₁) K).submatrix e₁.symm id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
    Matrix.reindex_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single (e₁ j) (fun x _ hx ↦ ite_eq_right fun h ↦ hx (by simp [← h])) (by simp)]
  simp

theorem single_perm_laurentMatrixMul {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂) (F : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) :
    (Finsupp.single 0 ((1 : Matrix (Fin n₁) (Fin n₁) K).submatrix e₂.symm id)).laurentMatrixMul F =
      (F.mapRange (Matrix.reindex e₂ e₁) (by rfl)).laurentMatrixMul
        (Finsupp.single 0 ((1 : Matrix (Fin m₁) (Fin m₁) K).submatrix e₁.symm id)) := by
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add F₁ F₂ h₁ h₂ =>
    rw [Finsupp.laurentMatrixMul_add,
      Finsupp.mapRange_add (fun _ _ ↦ by ext i j; rfl),
      Finsupp.add_laurentMatrixMul, h₁, h₂]
  | single k M =>
    rw [Finsupp.mapRange_single]
    simp [perm_mul_eq_reindex_mul_perm e₁ e₂ M]

theorem mapRange_reindex_laurentMatrixMul {m₁ m₂ n₁ n₂ l₁ l₂ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (F₂ : ℤ →₀ Matrix (Fin l₁) (Fin n₁) K)
    (G₁ : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K) (G₂ : ℤ →₀ Matrix (Fin l₂) (Fin n₂) K) :
    ((F₂.laurentKronecker G₂).mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv)
        (by rfl)).laurentMatrixMul
      ((F₁.laurentKronecker G₁).mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv)
        (by rfl)) =
      ((F₂.laurentMatrixMul F₁).laurentKronecker (G₂.laurentMatrixMul G₁)).mapRange
        (Matrix.reindex finProdFinEquiv finProdFinEquiv) (by rfl) := by
  ext k i j
  have hmul := congrFun (congrFun (congrArg DFunLike.coe
    (Finsupp.laurentMatrixMul_kronecker_laurentMatrixMul F₂ G₂ F₁ G₁).symm) k)
      (finProdFinEquiv.symm i)
  have hmul' := congrFun hmul (finProdFinEquiv.symm j)
  rw [Finsupp.laurentMatrixMul_apply,
    Finsupp.support_mapRange_of_injective _ _
      (Matrix.reindex finProdFinEquiv finProdFinEquiv).injective]
  simp only [Matrix.sum_apply, Finsupp.mapRange_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← hmul', Finsupp.laurentMatrixMul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [Matrix.submatrix_mul_equiv]

theorem mapRange_reindex_single {m₁ m₂ n₁ n₂ : ℕ} (k : ℤ)
    (A : Matrix (Fin m₁) (Fin n₁) K) (B : Matrix (Fin m₂) (Fin n₂) K) :
    ((Finsupp.single k A).laurentKronecker (Finsupp.single 0 B)).mapRange
      (Matrix.reindex finProdFinEquiv finProdFinEquiv) (by rfl) =
      Finsupp.single k (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)) := by
  rw [Finsupp.laurentKronecker_single_single, add_zero, Finsupp.mapRange_single]

theorem mapRange_reindex_add {α β γ δ : Type*} (e₁ : α ≃ γ) (e₂ : β ≃ δ)
    (F G : ℤ →₀ Matrix β α K) :
    (F + G).mapRange (Matrix.reindex e₂ e₁) (by rfl) =
      F.mapRange (Matrix.reindex e₂ e₁) (by rfl) +
        G.mapRange (Matrix.reindex e₂ e₁) (by rfl) :=
  Finsupp.mapRange_add (fun _ _ ↦ rfl) _ _

/-- Flatten the row and column pairs of each coefficient. -/
abbrev mapFlat {m₁ m₂ n₁ n₂ : ℕ} (F : ℤ →₀ Matrix (Fin n₁ × Fin n₂) (Fin m₁ × Fin m₂) K) :
    ℤ →₀ Matrix (Fin (n₁ * n₂)) (Fin (m₁ * m₂)) K :=
  F.mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv) (by rfl)

theorem mapRange_reindex_kronecker_assoc {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (F₂ : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K)
    (F₃ : ℤ →₀ Matrix (Fin n₃) (Fin m₃) K) :
    (mapFlat ((mapFlat (F₁.laurentKronecker F₂)).laurentKronecker F₃)).mapRange
      (Matrix.reindex (finCongr (Nat.mul_assoc n₁ n₂ n₃)) (finCongr (Nat.mul_assoc m₁ m₂ m₃)))
        (by rfl) =
      mapFlat (F₁.laurentKronecker (mapFlat (F₂.laurentKronecker F₃))) := by
  induction F₁ using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb => simp only [Finsupp.add_laurentKronecker,
        mapRange_reindex_add, ha, hb]
  | single _ _ =>
    induction F₂ using Finsupp.induction_linear with
    | zero => simp [Finsupp.mapRange_zero]
    | add _ _ ha hb =>
      simp only [Finsupp.laurentKronecker_add, Finsupp.add_laurentKronecker,
        mapRange_reindex_add, ha, hb]
    | single _ _ =>
      induction F₃ using Finsupp.induction_linear with
      | zero => simp [Finsupp.mapRange_zero]
      | add _ _ ha hb => simp only [Finsupp.laurentKronecker_add,
        mapRange_reindex_add, ha, hb]
      | single _ _ =>
        simp only [Finsupp.laurentKronecker_single_single, Finsupp.mapRange_single, add_assoc]
        exact congrArg (Finsupp.single _)
          (Matrix.reindex_finProdFinEquiv_kronecker_assoc _ _ _).symm

theorem mapRange_reindex_single_kronecker_left {m n : ℕ}
    (F : ℤ →₀ Matrix (Fin n) (Fin m) K) :
    (mapFlat ((Finsupp.single 0 (1 : Matrix (Fin 1) (Fin 1) K)).laurentKronecker F)).mapRange
      (Matrix.reindex (finCongr (Nat.one_mul n)) (finCongr (Nat.one_mul m)))
        (by rfl) = F := by
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb => simp only [Finsupp.laurentKronecker_add,
        mapRange_reindex_add, ha, hb]
  | single k M =>
    simp only [Finsupp.laurentKronecker_single_single, zero_add, Finsupp.mapRange_single]
    exact congrArg (Finsupp.single k) (Matrix.reindex_finProdFinEquiv_one_kronecker M)

theorem mapRange_reindex_single_kronecker_right {m n : ℕ}
    (F : ℤ →₀ Matrix (Fin n) (Fin m) K) :
    (mapFlat (F.laurentKronecker (Finsupp.single 0 (1 : Matrix (Fin 1) (Fin 1) K)))).mapRange
      (Matrix.reindex (finCongr (Nat.mul_one n)) (finCongr (Nat.mul_one m)))
        (by rfl) = F := by
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb => simp only [Finsupp.add_laurentKronecker,
        mapRange_reindex_add, ha, hb]
  | single k M =>
    simp only [Finsupp.laurentKronecker_single_single, add_zero, Finsupp.mapRange_single]
    exact congrArg (Finsupp.single k) (Matrix.reindex_finProdFinEquiv_kronecker_one M)

theorem mapRange_reindex_kronecker_comm {m₁ m₂ n₁ n₂ : ℕ}
    (F : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (G : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K) :
    (mapFlat (F.laurentKronecker G)).mapRange
      (Matrix.reindex finMulCommEquiv finMulCommEquiv) (by rfl) =
      mapFlat (G.laurentKronecker F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb =>
    simp only [Finsupp.add_laurentKronecker, Finsupp.laurentKronecker_add,
      mapRange_reindex_add, ha, hb]
  | single _ _ =>
    induction G using Finsupp.induction_linear with
    | zero => simp [Finsupp.mapRange_zero]
    | add _ _ ha hb =>
      simp only [Finsupp.laurentKronecker_add, Finsupp.add_laurentKronecker,
        mapRange_reindex_add, ha, hb]
    | single _ _ =>
      simp only [Finsupp.laurentKronecker_single_single, Finsupp.mapRange_single, add_comm]
      exact congrArg (Finsupp.single _) (Matrix.reindex_finProdFinEquiv_kronecker_comm _ _)

/-- The Laurent family concentrated at the permutation matrix in degree zero. -/
abbrev perm {m n : ℕ} (e : Fin m ≃ Fin n) : ℤ →₀ Matrix (Fin n) (Fin m) K :=
  Finsupp.single 0 ((1 : Matrix (Fin m) (Fin m) K).submatrix e.symm id)

theorem perm_single_mul {m n l : ℕ} (e₁ : Fin m ≃ Fin n) (e₂ : Fin n ≃ Fin l) :
    (perm (K := K) e₂).laurentMatrixMul (perm (K := K) e₁) = perm (e₁.trans e₂) := by
  rw [perm, perm, perm, Finsupp.laurentMatrixMul_single_single, add_zero, perm_mul_perm]

theorem reindex_single_perm_kronecker {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    mapFlat ((perm (K := K) e₁).laurentKronecker (perm (K := K) e₂)) = perm (flatProd e₁ e₂) := by
  rw [perm, perm, perm, mapFlat, mapRange_reindex_single, reindex_perm_kronecker]

theorem mapRange_reindex_single_one (m n : ℕ) :
    mapFlat ((Finsupp.single (0 : ℤ) (1 : Matrix (Fin m) (Fin m) K)).laurentKronecker
      (Finsupp.single (0 : ℤ) (1 : Matrix (Fin n) (Fin n) K))) =
      Finsupp.single (0 : ℤ) (1 : Matrix (Fin (m * n)) (Fin (m * n)) K) := by
  rw [mapFlat, mapRange_reindex_single, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

end Matrix.Laurent
