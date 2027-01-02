/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Data.Multiset.Filter
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The index of a square matrix

The index `Matrix.negIndex A` of a square matrix `A` over a linearly ordered integral domain is
the number of negative roots of its characteristic polynomial, counted with multiplicity. For a
real symmetric matrix these roots are the eigenvalues, so the index is the number of negative
eigenvalues (`Matrix.IsHermitian.negIndex_eq_card_eigenvalues_neg`), which is the Morse index when
`A` is the Hessian of a function at a critical point. Because it is read off the characteristic
polynomial, the index is defined for every square matrix, needs no symmetry hypothesis and is
invariant under similarity.

For a non-symmetric matrix the index counts only the real negative roots: the rotation matrix
`!![0, -1; 1, 0]`, with characteristic polynomial `X² + 1`, has index `0`.

## Main definitions

* `Matrix.negIndex A`: the number of negative roots of the characteristic polynomial of `A`.

## Main results

* `Matrix.negIndex_diagonal`: the index of a diagonal matrix is its number of negative entries.
* `Matrix.negIndex_le_card`: the index is at most the size of the matrix.
* `Matrix.negIndex_units_conj`, `Matrix.negIndex_units_conj'`, `Matrix.negIndex_submatrix_equiv`
  and `Matrix.negIndex_transpose`: invariance under similarity, reindexing and transposition.
* `Matrix.neg_one_pow_negIndex_mul_abs_det`: for a real square matrix,
  `(-1) ^ A.negIndex * |det A| = det A`; in particular a nonsingular `A` has determinant of sign
  `(-1) ^ A.negIndex`.
-/

public section

open Polynomial

namespace Matrix

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section Domain

variable [CommRing R] [IsDomain R] [LinearOrder R]

/-- The **index** of a square matrix: the number of negative roots of its characteristic
polynomial, counted with multiplicity. For a real symmetric matrix this is the number of negative
eigenvalues. -/
noncomputable def negIndex (A : Matrix ι ι R) : ℕ :=
  Multiset.card (A.charpoly.roots.filter (· < 0))

theorem negIndex_def (A : Matrix ι ι R) :
    A.negIndex = Multiset.card (A.charpoly.roots.filter (· < 0)) :=
  (rfl)

/-- The index of `A` only depends on its characteristic polynomial. -/
theorem negIndex_congr_charpoly {A : Matrix ι ι R} {B : Matrix κ κ R}
    (h : A.charpoly = B.charpoly) : A.negIndex = B.negIndex := by
  rw [negIndex_def, negIndex_def, h]

/-- The index is at most the size of the matrix. -/
theorem negIndex_le_card (A : Matrix ι ι R) : A.negIndex ≤ Fintype.card ι := by
  calc A.negIndex ≤ Multiset.card A.charpoly.roots :=
        Multiset.card_le_card (Multiset.filter_le _ _)
    _ ≤ A.charpoly.natDegree := card_roots' _
    _ = Fintype.card ι := charpoly_natDegree_eq_dim A

omit [DecidableEq κ] in
/-- The index of a matrix whose characteristic polynomial is `∏ᵢ (X - d i)` is the number of
negative `d i`. -/
theorem negIndex_of_charpoly_eq_prod {A : Matrix ι ι R} {d : κ → R}
    (h : A.charpoly = ∏ i, (X - C (d i))) :
    A.negIndex = (Finset.univ.filter fun i ↦ d i < 0).card := by
  rw [negIndex_def, h, roots_prod_X_sub_C_map, Multiset.filter_map, Multiset.card_map,
    Finset.card_def, Finset.filter_val]
  rfl

/-- The index of a diagonal matrix is the number of its negative diagonal entries. -/
@[simp]
theorem negIndex_diagonal (d : ι → R) :
    (diagonal d).negIndex = (Finset.univ.filter fun i ↦ d i < 0).card :=
  negIndex_of_charpoly_eq_prod (charpoly_diagonal d)

/-- The zero matrix has index `0`. -/
@[simp]
theorem negIndex_zero : (0 : Matrix ι ι R).negIndex = 0 := by
  simpa using negIndex_diagonal (ι := ι) (0 : ι → R)

/-- A matrix indexed by an empty type has index `0`. -/
@[simp]
theorem negIndex_of_isEmpty [IsEmpty ι] (A : Matrix ι ι R) : A.negIndex = 0 :=
  Nat.le_zero.mp ((negIndex_le_card A).trans_eq Fintype.card_of_isEmpty)

/-- The index is invariant under similarity `N ↦ M N M⁻¹`. -/
@[simp]
theorem negIndex_units_conj (M : (Matrix ι ι R)ˣ) (N : Matrix ι ι R) :
    (M.val * N * M.val⁻¹).negIndex = N.negIndex :=
  negIndex_congr_charpoly (charpoly_units_conj M N)

/-- The index is invariant under similarity `N ↦ M⁻¹ N M`. -/
@[simp]
theorem negIndex_units_conj' (M : (Matrix ι ι R)ˣ) (N : Matrix ι ι R) :
    (M.val⁻¹ * N * M.val).negIndex = N.negIndex :=
  negIndex_congr_charpoly (charpoly_units_conj' M N)

/-- The index does not change when the rows and columns are reindexed by the same equivalence. -/
@[simp]
theorem negIndex_submatrix_equiv (e : κ ≃ ι) (A : Matrix ι ι R) :
    (A.submatrix e e).negIndex = A.negIndex :=
  negIndex_congr_charpoly (by simpa using charpoly_reindex e.symm A)

/-- The index does not change under transposition. -/
@[simp]
theorem negIndex_transpose (A : Matrix ι ι R) : Aᵀ.negIndex = A.negIndex :=
  negIndex_congr_charpoly (charpoly_transpose A)

end Domain

section StrictOrderedRing

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The identity matrix has index `0`. -/
@[simp]
theorem negIndex_one : (1 : Matrix ι ι R).negIndex = 0 := by
  rw [← diagonal_one, negIndex_diagonal]
  simp

/-- The negative of the identity matrix has full index. -/
@[simp]
theorem negIndex_neg_one : (-1 : Matrix ι ι R).negIndex = Fintype.card ι := by
  rw [← diagonal_one, diagonal_neg, negIndex_diagonal]
  simp

end StrictOrderedRing

/-- **The sign of the determinant.** For a real square matrix,
`(-1) ^ A.negIndex * |det A| = det A`; in particular a nonsingular `A` has determinant of sign
`(-1) ^ A.negIndex`. -/
theorem neg_one_pow_negIndex_mul_abs_det (A : Matrix ι ι ℝ) :
    (-1) ^ A.negIndex * |A.det| = A.det := by
  -- The real characteristic roots contribute their signs, and each conjugate pair of nonreal
  -- roots a positive factor.
  rcases eq_or_ne A.det 0 with h | h
  · simp [h]
  have hX : (aeval A (X : ℝ[X])).det ≠ 0 := by simpa using h
  have hsign : SignType.sign A.det = (-1) ^ A.negIndex := by
    have hs := A.sign_det_aeval X hX
    rw [aeval_X] at hs
    rw [hs, negIndex_def, ← Multiset.prod_map_ite_one]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun x hx ↦ ?_)
    have hx0 : x ≠ 0 := by simpa using eval_ne_zero_of_det_aeval_ne_zero A X hX hx
    rcases hx0.lt_or_gt with hx' | hx'
    · simp [hx', sign_neg hx']
    · simp [hx'.not_gt, sign_pos hx']
  have key := sign_mul_abs A.det
  rw [hsign] at key
  simpa using key

end Matrix
