/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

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
* `Matrix.negIndex_submatrix_equiv` and `Matrix.negIndex_transpose`: invariance under reindexing
  and transposition.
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
  have hroots : A.charpoly.roots = Finset.univ.val.map d := by
    have hmap : Finset.univ.val.map (fun i ↦ X - C (d i)) =
        (Finset.univ.val.map d).map fun a ↦ X - C a := by
      rw [Multiset.map_map]; rfl
    rw [h, Finset.prod_eq_multiset_prod, hmap]
    exact roots_multiset_prod_X_sub_C _
  rw [negIndex_def, hroots, Multiset.filter_map, Multiset.card_map, Finset.card_def,
    Finset.filter_val]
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

end Matrix
