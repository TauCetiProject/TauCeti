/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Matrix.Mul
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Partitioned matrices indexed by `Fin (m + n)`

Mathlib's `Matrix.fromRows`, `Matrix.fromCols` and `Matrix.fromBlocks` are indexed by sum types.
Reindexed along `finSumFinEquiv`, they become matrices indexed by `Fin (m + n)`, and their
products with a vector are read off with `Fin.append`, `Fin.castAdd` and `Fin.natAdd` instead of
`Sum.elim`, `Sum.inl` and `Sum.inr`.

## Main results

* `Matrix.reindex_fromRows_mulVec`: stacking the rows of `A₁` above those of `A₂` stacks the
  products `A₁ v` and `A₂ v`.
* `Matrix.reindex_fromCols_mulVec`: placing the columns of `B₁` before those of `B₂` sends `v` to
  `B₁ v₁ + B₂ v₂`, for the two parts `v₁` and `v₂` of `v`.
* `Matrix.reindex_fromBlocks_mulVec`: the product of a `2 × 2` block matrix with a vector.
-/

public section

namespace Matrix

variable {R : Type*}

/-- Stacking the rows of `A₁` above those of `A₂`, indexed by `Fin (m₁ + m₂)`, stacks the products
of `A₁` and `A₂` with a vector. -/
theorem reindex_fromRows_mulVec [Semiring R] {m₁ m₂ : ℕ} {n : Type*} [Fintype n]
    (A₁ : Matrix (Fin m₁) n R) (A₂ : Matrix (Fin m₂) n R) (v : n → R) :
    reindex finSumFinEquiv (Equiv.refl n) (fromRows A₁ A₂) *ᵥ v =
      Fin.append (A₁ *ᵥ v) (A₂ *ᵥ v) := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Equiv.coe_refl,
    Function.comp_id, fromRows_mulVec, Fin.sumElim_comp_finSumFinEquiv_symm]

/-- Placing the columns of `B₁` before those of `B₂`, indexed by `Fin (n₁ + n₂)`, sends `v` to
`B₁ v₁ + B₂ v₂`, where `v₁` and `v₂` are the first `n₁` and the last `n₂` entries of `v`. -/
theorem reindex_fromCols_mulVec [Semiring R] {m : Type*} {n₁ n₂ : ℕ}
    (B₁ : Matrix m (Fin n₁) R) (B₂ : Matrix m (Fin n₂) R) (v : Fin (n₁ + n₂) → R) :
    reindex (Equiv.refl m) finSumFinEquiv (fromCols B₁ B₂) *ᵥ v =
      B₁ *ᵥ (v ∘ Fin.castAdd n₂) + B₂ *ᵥ (v ∘ Fin.natAdd n₁) := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_id, fromCols_mulVec]
  simp only [Function.comp_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- The product of the `2 × 2` block matrix with blocks `A`, `B`, `C`, `D`, indexed by
`Fin (m₁ + m₂)` and `Fin (n₁ + n₂)`, with a vector `v` whose first `n₁` and last `n₂` entries are
`v₁` and `v₂` stacks `A v₁ + B v₂` above `C v₁ + D v₂`. -/
theorem reindex_fromBlocks_mulVec [NonUnitalNonAssocSemiring R] {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₁) (Fin n₂) R)
    (C : Matrix (Fin m₂) (Fin n₁) R) (D : Matrix (Fin m₂) (Fin n₂) R) (v : Fin (n₁ + n₂) → R) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D) *ᵥ v =
      Fin.append (A *ᵥ (v ∘ Fin.castAdd n₂) + B *ᵥ (v ∘ Fin.natAdd n₁))
        (C *ᵥ (v ∘ Fin.castAdd n₂) + D *ᵥ (v ∘ Fin.natAdd n₁)) := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, fromBlocks_mulVec,
    Fin.sumElim_comp_finSumFinEquiv_symm]
  simp only [Function.comp_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

end Matrix
