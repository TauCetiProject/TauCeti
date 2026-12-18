/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Logic.Equiv.Fin.ProdFin
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# Kronecker products with flattened finite indices

After flattening the row and column pairs via `finProdFinEquiv`, associativity and the unit
laws reindex along equalities of sizes. Swapping the factors permutes the entries via
`TauCeti.finMulCommEquiv`.
-/

public section

open scoped Kronecker

namespace Matrix

/-- Flattening the index pairs of a triple Kronecker product with `finProdFinEquiv` is associative
up to the `finCongr` reindexing along `Nat.mul_assoc`. -/
theorem reindex_finProdFinEquiv_kronecker_assoc {α : Type*} [Semigroup α] {m n l m' n' l' : ℕ}
    (A : Matrix (Fin m) (Fin m') α) (B : Matrix (Fin n) (Fin n') α)
    (C : Matrix (Fin l) (Fin l') α) :
    reindex finProdFinEquiv finProdFinEquiv
        (A ⊗ₖ reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ C)) =
      reindex (finCongr (Nat.mul_assoc m n l)) (finCongr (Nat.mul_assoc m' n' l'))
        (reindex finProdFinEquiv finProdFinEquiv
          (reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) ⊗ₖ C)) := by
  have key : ∀ {m n l : ℕ} (i : Fin (m * (n * l))),
      (Equiv.prodAssoc _ _ _).symm
          (Prod.map id finProdFinEquiv.symm (finProdFinEquiv.symm i)) =
        Prod.map finProdFinEquiv.symm id
          (finProdFinEquiv.symm ((finCongr (Nat.mul_assoc m n l)).symm i)) := by
    intro m n l i
    obtain ⟨⟨a, bc⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective bc
    rw [Equiv.symm_apply_apply, Prod.map_apply, Equiv.symm_apply_apply,
      ← TauCeti.finProdFinEquiv_assoc, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp
  simp only [reindex_apply, kroneckerMap_submatrix_left, kroneckerMap_submatrix_right,
    submatrix_submatrix, ← kronecker_assoc']
  congr 1 <;> funext i <;> exact key i

/-- Flattening `1 ⊗ₖ B` with `finProdFinEquiv`, where `1` is the `1 × 1` identity matrix, recovers
`B` up to the `finCongr` reindexing along `Nat.one_mul`. -/
theorem reindex_finProdFinEquiv_one_kronecker {α : Type*} [MulZeroOneClass α] {n n' : ℕ}
    (B : Matrix (Fin n) (Fin n') α) :
    reindex (finCongr (Nat.one_mul n)) (finCongr (Nat.one_mul n'))
      (reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin 1) (Fin 1) α) ⊗ₖ B)) = B := by
  have h : ∀ {n : ℕ} (i : Fin n),
      (finCongr (Nat.one_mul n)).symm i = finProdFinEquiv ((0 : Fin 1), i) := fun i ↦
    (Equiv.symm_apply_eq _).mpr (TauCeti.finProdFinEquiv_zero_left _ i).symm
  ext i j
  simp only [reindex_apply, submatrix_apply, h, Equiv.symm_apply_apply, kroneckerMap_apply,
    one_apply_eq, one_mul]

/-- Flattening `A ⊗ₖ 1` with `finProdFinEquiv`, where `1` is the `1 × 1` identity matrix, recovers
`A` up to the `finCongr` reindexing along `Nat.mul_one`. -/
theorem reindex_finProdFinEquiv_kronecker_one {α : Type*} [MulZeroOneClass α] {n n' : ℕ}
    (A : Matrix (Fin n) (Fin n') α) :
    reindex (finCongr (Nat.mul_one n)) (finCongr (Nat.mul_one n'))
      (reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) α))) = A := by
  have h : ∀ {n : ℕ} (i : Fin n),
      (finCongr (Nat.mul_one n)).symm i = finProdFinEquiv (i, (0 : Fin 1)) := fun i ↦
    (Equiv.symm_apply_eq _).mpr (TauCeti.finProdFinEquiv_zero_right _ i).symm
  ext i j
  simp only [reindex_apply, submatrix_apply, h, Equiv.symm_apply_apply, kroneckerMap_apply,
    one_apply_eq, mul_one]

/-- After flattening with `finProdFinEquiv`, exchanging the Kronecker factors is reindexing along
`TauCeti.finMulCommEquiv`. -/
theorem reindex_finProdFinEquiv_kronecker_comm {α : Type*} [CommMagma α] {m n m' n' : ℕ}
    (A : Matrix (Fin m) (Fin m') α) (B : Matrix (Fin n) (Fin n') α) :
    reindex (TauCeti.finMulCommEquiv : Fin (m * n) ≃ Fin (n * m))
      (TauCeti.finMulCommEquiv : Fin (m' * n') ≃ Fin (n' * m'))
      (reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)) =
      reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ A) := by
  ext i j
  obtain ⟨⟨b, a⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b', a'⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [reindex_apply, submatrix_apply, TauCeti.finMulCommEquiv_symm,
    TauCeti.finMulCommEquiv_finProdFinEquiv, Equiv.symm_apply_apply, kroneckerMap_apply, mul_comm]

end Matrix
