/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.SymplecticGroup
-- Non-public, used only in the proof: isotropic dual partners of an isotropic family, and the
-- criterion for a symplectic matrix in terms of its rows.
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basis
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Completing a Lagrangian frame to a symplectic matrix

Let `R` be a commutative ring and `J` the standard alternating matrix (`Matrix.J`). The left half
of a symplectic matrix is a `2m × m` matrix `X` with `Xᵀ J X = 0` and a left inverse. The first
condition holds for the left half of every symplectic similitude
(`Matrix.transpose_mul_J_mul_eq_zero_of_fromCols`). This file proves the converse: every such `X`
is the left half of a symplectic matrix (`SymplecticGroup.exists_fromCols_mem_iff`).

Over a field, a left inverse says that the columns of `X` are linearly independent, so they form a
basis of a Lagrangian subspace. For abstract symplectic spaces over a field, the extension of such a
basis is in `TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basis`.

## Main results

* `Matrix.transpose_mul_J_mul_eq_zero_of_fromCols`: the left half of a symplectic similitude is
  isotropic.
* `SymplecticGroup.exists_fromCols_mem_iff`: the left halves of symplectic matrices.

## References

* E. Artin, *Geometric Algebra* (1957), Theorem 3.7, over a field.
-/

public section

namespace Matrix

/-- The matrix `Aᵀ N A` for `A = fromCols X Y`, in blocks. -/
theorem transpose_fromCols_mul_mul_fromCols {m n₁ n₂ R : Type*} [Fintype m] [Semiring R]
    (X : Matrix m n₁ R) (Y : Matrix m n₂ R) (N : Matrix m m R) :
    (fromCols X Y)ᵀ * N * fromCols X Y =
      fromBlocks (Xᵀ * N * X) (Xᵀ * N * Y) (Yᵀ * N * X) (Yᵀ * N * Y) := by
  rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]

variable {l R : Type*} [DecidableEq l] [Fintype l] [CommRing R]

/-- **The left half of a symplectic similitude is isotropic.** If `M = fromCols X Y` satisfies
`Mᵀ J M = c • J`, as a symplectic matrix or a symplectic similitude does, then `Xᵀ J X = 0`. -/
theorem transpose_mul_J_mul_eq_zero_of_fromCols {X Y : Matrix (l ⊕ l) l R} {c : R}
    (h : (fromCols X Y)ᵀ * J l R * fromCols X Y = c • J l R) : Xᵀ * J l R * X = 0 := by
  rw [transpose_fromCols_mul_mul_fromCols, J, fromBlocks_smul, smul_zero] at h
  exact (fromBlocks_inj.1 h).1

end Matrix

namespace SymplecticGroup

open Matrix

variable {l R : Type*} [DecidableEq l] [Fintype l] [CommRing R]

/-- **Completion of a Lagrangian frame.** A `2m × m` matrix `X` over a commutative ring is the left
half of a symplectic matrix exactly when `X` has a left inverse and `Xᵀ J X = 0`. -/
theorem exists_fromCols_mem_iff {X : Matrix (l ⊕ l) l R} :
    (∃ Y : Matrix (l ⊕ l) l R, fromCols X Y ∈ symplecticGroup l R) ↔
      (∃ L : Matrix l (l ⊕ l) R, L * X = 1) ∧ Xᵀ * J l R * X = 0 := by
  refine ⟨fun ⟨Y, hY⟩ ↦ ?_, fun ⟨⟨L, hL⟩, hX⟩ ↦ ?_⟩
  · rw [SymplecticGroup.mem_iff', transpose_fromCols_mul_mul_fromCols, J] at hY
    obtain ⟨hX, -, hYX, -⟩ := fromBlocks_inj.1 hY
    exact ⟨⟨_, hYX⟩, hX⟩
  have hXX (i j : l) : toBilin' (J l R) (Xᵀ i) (Xᵀ j) = 0 := by
    rw [toBilin'_apply', ← mul_mul_apply, hX, Matrix.zero_apply]
  -- The rows of `-L J` are dual to the columns of `X`. Make them isotropic.
  have hLJ : -(L * J l R) * J l R = L := by simp [Matrix.mul_assoc, J_squared]
  obtain ⟨f, hfX, hff⟩ := (isAlt_toBilin'_J l R).exists_dual_isotropic_family Xᵀ (-(L * J l R)) hXX
    fun i j ↦ by rw [toBilin'_apply', ← mul_mul_apply, hLJ, hL, Matrix.one_apply]
  -- The rows `Xᵀ i` and `f i` have Gram matrix `J`.
  refine ⟨(of f)ᵀ, ?_⟩
  rw [← SymplecticGroup.transpose_mem_iff, transpose_fromCols, transpose_transpose,
    mem_symplecticGroup_iff_forall_toBilin'_J]
  have hinl (i : l) : fromRows Xᵀ (of f) (Sum.inl i) = Xᵀ i :=
    funext fun _ ↦ fromRows_apply_inl _ _ _ _
  have hinr (i : l) : fromRows Xᵀ (of f) (Sum.inr i) = f i :=
    funext fun _ ↦ fromRows_apply_inr _ _ _ _
  rintro (i | i) (j | j)
  · rw [hinl, hinl, hXX, J, fromBlocks_apply₁₁, Matrix.zero_apply]
  · rw [hinl, hinr, ← (isAlt_toBilin'_J l R).neg_eq, hfX]
    simp [J, Matrix.one_apply, eq_comm]
  · rw [hinl, hinr, hfX, J, fromBlocks_apply₂₁, Matrix.one_apply]
  · rw [hinr, hinr, hff, J, fromBlocks_apply₂₂, Matrix.zero_apply]

end SymplecticGroup
