/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Laurent.Basic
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

namespace Finsupp

open Matrix

variable {K : Type*}

/-- Flatten the row and column pairs of each coefficient. -/
abbrev laurentFlatten [Zero K] {m₁ m₂ n₁ n₂ : ℕ}
    (F : ℤ →₀ Matrix (Fin n₁ × Fin n₂) (Fin m₁ × Fin m₂) K) :
    ℤ →₀ Matrix (Fin (n₁ * n₂)) (Fin (m₁ * m₂)) K :=
  F.mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv) (by rfl)

theorem laurentFlatten_laurentMatrixMul_laurentKronecker_laurentMatrixMul [CommSemiring K]
    {m₁ m₂ n₁ n₂ l₁ l₂ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (F₂ : ℤ →₀ Matrix (Fin l₁) (Fin n₁) K)
    (G₁ : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K) (G₂ : ℤ →₀ Matrix (Fin l₂) (Fin n₂) K) :
    (F₂.laurentKronecker G₂).laurentFlatten.laurentMatrixMul
      (F₁.laurentKronecker G₁).laurentFlatten =
      ((F₂.laurentMatrixMul F₁).laurentKronecker (G₂.laurentMatrixMul G₁)).laurentFlatten := by
  ext k i j
  have hmul := congrFun (congrFun (congrArg DFunLike.coe
    (Finsupp.laurentMatrixMul_laurentKronecker_laurentMatrixMul F₂ G₂ F₁ G₁).symm) k)
      (finProdFinEquiv.symm i)
  have hmul' := congrFun hmul (finProdFinEquiv.symm j)
  rw [Finsupp.laurentMatrixMul_apply,
    Finsupp.support_mapRange_of_injective _ _
      (Matrix.reindex finProdFinEquiv finProdFinEquiv).injective]
  simp only [Matrix.sum_apply, Finsupp.mapRange_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← hmul', Finsupp.laurentMatrixMul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [Matrix.submatrix_mul_equiv]

theorem laurentFlatten_single_laurentKronecker_single_zero [NonUnitalNonAssocSemiring K]
    {m₁ m₂ n₁ n₂ : ℕ} (k : ℤ)
    (A : Matrix (Fin m₁) (Fin n₁) K) (B : Matrix (Fin m₂) (Fin n₂) K) :
    ((Finsupp.single k A).laurentKronecker (Finsupp.single 0 B)).laurentFlatten =
      Finsupp.single k (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)) := by
  rw [laurentFlatten, Finsupp.laurentKronecker_single_single, add_zero, Finsupp.mapRange_single]

theorem reindex_laurentFlatten_laurentKronecker_assoc [Semiring K]
    {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (F₂ : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K)
    (F₃ : ℤ →₀ Matrix (Fin n₃) (Fin m₃) K) :
    (laurentFlatten ((laurentFlatten (F₁.laurentKronecker F₂)).laurentKronecker F₃)).mapRange
      (Matrix.reindex (finCongr (Nat.mul_assoc n₁ n₂ n₃)) (finCongr (Nat.mul_assoc m₁ m₂ m₃)))
        (by rfl) =
      laurentFlatten (F₁.laurentKronecker (laurentFlatten (F₂.laurentKronecker F₃))) := by
  unfold laurentFlatten
  induction F₁ using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb => simp only [Finsupp.add_laurentKronecker,
        Finsupp.mapRange_add (f := Matrix.reindex (α := K) _ _) (fun _ _ ↦ rfl), ha, hb]
  | single _ _ =>
    induction F₂ using Finsupp.induction_linear with
    | zero => simp [Finsupp.mapRange_zero]
    | add _ _ ha hb =>
      simp only [Finsupp.laurentKronecker_add, Finsupp.add_laurentKronecker,
        Finsupp.mapRange_add (f := Matrix.reindex (α := K) _ _) (fun _ _ ↦ rfl), ha, hb]
    | single _ _ =>
      induction F₃ using Finsupp.induction_linear with
      | zero => simp [Finsupp.mapRange_zero]
      | add _ _ ha hb => simp only [Finsupp.laurentKronecker_add,
        Finsupp.mapRange_add (f := Matrix.reindex (α := K) _ _) (fun _ _ ↦ rfl), ha, hb]
      | single _ _ =>
        simp only [Finsupp.laurentKronecker_single_single, Finsupp.mapRange_single, add_assoc]
        exact congrArg (Finsupp.single _)
          (Matrix.reindex_finProdFinEquiv_kronecker_assoc _ _ _).symm

theorem reindex_laurentFlatten_single_one_laurentKronecker [Semiring K]
    {m n : ℕ}
    (F : ℤ →₀ Matrix (Fin n) (Fin m) K) :
    (laurentFlatten ((Finsupp.single 0 (1 : Matrix (Fin 1) (Fin 1) K)).laurentKronecker F)).mapRange
      (Matrix.reindex (finCongr (Nat.one_mul n)) (finCongr (Nat.one_mul m)))
        (by rfl) = F := by
  unfold laurentFlatten
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb => simp only [Finsupp.laurentKronecker_add,
        Finsupp.mapRange_add (f := Matrix.reindex (α := K) _ _) (fun _ _ ↦ rfl), ha, hb]
  | single k M =>
    simp only [Finsupp.laurentKronecker_single_single, zero_add, Finsupp.mapRange_single]
    exact congrArg (Finsupp.single k) (Matrix.reindex_finProdFinEquiv_one_kronecker M)

theorem reindex_laurentFlatten_laurentKronecker_single_one [Semiring K]
    {m n : ℕ}
    (F : ℤ →₀ Matrix (Fin n) (Fin m) K) :
    (laurentFlatten (F.laurentKronecker (Finsupp.single 0 (1 : Matrix (Fin 1) (Fin 1) K)))).mapRange
      (Matrix.reindex (finCongr (Nat.mul_one n)) (finCongr (Nat.mul_one m)))
        (by rfl) = F := by
  unfold laurentFlatten
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb => simp only [Finsupp.add_laurentKronecker,
        Finsupp.mapRange_add (f := Matrix.reindex (α := K) _ _) (fun _ _ ↦ rfl), ha, hb]
  | single k M =>
    simp only [Finsupp.laurentKronecker_single_single, add_zero, Finsupp.mapRange_single]
    exact congrArg (Finsupp.single k) (Matrix.reindex_finProdFinEquiv_kronecker_one M)

theorem reindex_laurentFlatten_laurentKronecker_comm [CommSemiring K]
    {m₁ m₂ n₁ n₂ : ℕ}
    (F : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (G : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K) :
    (laurentFlatten (F.laurentKronecker G)).mapRange
      (Matrix.reindex finMulCommEquiv finMulCommEquiv) (by rfl) =
      laurentFlatten (G.laurentKronecker F) := by
  unfold laurentFlatten
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb =>
    simp only [Finsupp.add_laurentKronecker, Finsupp.laurentKronecker_add,
      Finsupp.mapRange_add (f := Matrix.reindex (α := K) _ _) (fun _ _ ↦ rfl), ha, hb]
  | single _ _ =>
    induction G using Finsupp.induction_linear with
    | zero => simp [Finsupp.mapRange_zero]
    | add _ _ ha hb =>
      simp only [Finsupp.laurentKronecker_add, Finsupp.add_laurentKronecker,
        Finsupp.mapRange_add (f := Matrix.reindex (α := K) _ _) (fun _ _ ↦ rfl), ha, hb]
    | single _ _ =>
      simp only [Finsupp.laurentKronecker_single_single, Finsupp.mapRange_single, add_comm]
      exact congrArg (Finsupp.single _) (Matrix.reindex_finProdFinEquiv_kronecker_comm _ _)

theorem laurentFlatten_laurentPEquivMatrix_laurentKronecker [Semiring K] {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    ((laurentPEquivMatrix (K := K) e₁).laurentKronecker (laurentPEquivMatrix e₂)).laurentFlatten =
      laurentPEquivMatrix (finProdFinCongr e₁ e₂) := by
  rw [laurentPEquivMatrix, laurentPEquivMatrix, laurentPEquivMatrix,
    laurentFlatten_single_laurentKronecker_single_zero, Matrix.reindex_toPEquiv_toMatrix_kronecker]

theorem laurentFlatten_single_one_laurentKronecker_single_one [Semiring K] (m n : ℕ) :
    laurentFlatten ((Finsupp.single (0 : ℤ) (1 : Matrix (Fin m) (Fin m) K)).laurentKronecker
      (Finsupp.single (0 : ℤ) (1 : Matrix (Fin n) (Fin n) K))) =
      Finsupp.single (0 : ℤ) (1 : Matrix (Fin (m * n)) (Fin (m * n)) K) := by
  rw [laurentFlatten_single_laurentKronecker_single_zero, Matrix.one_kronecker_one,
    Matrix.reindex_apply, Matrix.submatrix_one_equiv]

end Finsupp
