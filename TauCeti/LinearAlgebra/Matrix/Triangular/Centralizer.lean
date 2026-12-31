/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The centralizer of the invertible upper triangular matrices

Over an integral domain with a unit other than `1`, a square matrix which commutes with every
invertible upper triangular matrix is a scalar matrix. Over the field with two elements the
invertible upper triangular matrices are unipotent, and the elementary matrix in the top right
corner commutes with all of them.

## Main results

* `Matrix.exists_eq_smul_one_of_forall_commute_blockTriangular`: a matrix commuting with the
  invertible upper triangular matrices is scalar.
-/

public section

namespace Matrix

/-- **The centralizer of the invertible upper triangular matrices consists of scalars.** Over an
integral domain with a unit other than `1`, for instance a field with more than two elements, a
matrix commuting with every invertible upper triangular matrix is a scalar matrix. -/
theorem exists_eq_smul_one_of_forall_commute_blockTriangular {ι R : Type*} [Fintype ι]
    [LinearOrder ι] [CommRing R] [IsDomain R] [Nontrivial Rˣ] {T : Matrix ι ι R}
    (hT : ∀ M : Matrix ι ι R, IsUnit M.det → M.BlockTriangular id → Commute T M) :
    ∃ c : R, T = c • 1 := by
  obtain ⟨t, ht⟩ := exists_ne (1 : Rˣ)
  -- Commuting with the diagonal matrix with one entry `t ≠ 1` kills the off-diagonal entries.
  have hoff (i j : ι) (hij : i ≠ j) : T i j = 0 := by
    have h := congrFun₂ (hT (diagonal (Function.update 1 j t.val))
      (by simp [Finset.prod_update_of_mem]) (blockTriangular_diagonal _)).eq i j
    rw [mul_diagonal, diagonal_mul, Function.update_self, Function.update_of_ne hij,
      Pi.one_apply, one_mul] at h
    exact (mul_right_eq_self₀.mp h).resolve_left (by simpa using ht)
  -- Commuting with a transvection makes two diagonal entries equal.
  have hdiag (i j : ι) (hij : i < j) : T i i = T j j := by
    have h := congrFun₂ (hT (transvection i j 1) (by simp [det_transvection_of_ne i j hij.ne])
      (blockTriangular_transvection hij.le 1)).eq i j
    simpa [transvection, mul_add, add_mul, hoff i j hij.ne] using h
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨a⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  refine ⟨T a a, ext fun i j ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · rcases lt_trichotomy i a with h | rfl | h
    · simp [hdiag i a h]
    · simp
    · simp [hdiag a i h]
  · simp [hoff i j hij, hij]

end Matrix
