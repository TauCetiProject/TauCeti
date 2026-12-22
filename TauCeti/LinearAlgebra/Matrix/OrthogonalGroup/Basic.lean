/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Scalar, diagonal and determinant facts for orthogonal matrices

A scalar matrix `c • 1` over a nonempty index type lies in the orthogonal group of the standard
symmetric form only when `c ^ 2 = 1`. For an empty index type every scalar qualifies.

Over a ring without zero divisors an orthogonal matrix has determinant `1` or `-1`, and both values
occur as soon as the index type is nonempty: the diagonal reflection negating one coordinate is an
orthogonal matrix of determinant `-1`.

Permutation matrices are orthogonal, and a matrix is orthogonal exactly when it preserves the dot
product. The columns of an orthogonal matrix are orthonormal for the dot product. The special
orthogonal group includes into the orthogonal group as a monoid hom, and in both groups the inverse
is the transpose. For a trivial star operation the unitary elements of the general linear group
are the orthogonal matrices.

## Main definitions

* `TauCeti.orthogonalDiagonalReflection`: the diagonal orthogonal matrix negating one coordinate.
* `Matrix.specialOrthogonalGroup.toOrthogonalGroup`: the inclusion `SO(n) →* O(n)`.

## Main declarations

* `TauCeti.sq_eq_one_of_smul_one_mem_orthogonalGroup`: a scalar orthogonal matrix over a nonempty
  index type has scalar a square root of one.
* `TauCeti.det_mul_self_of_mem_orthogonalGroup`: the determinant of an orthogonal matrix squares to
  one.
* `TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup`: the determinant of an orthogonal matrix
  is `1` or `-1`.
* `TauCeti.det_orthogonalDiagonalReflection`: the diagonal reflection has determinant `-1`.
* `TauCeti.orthogonalDiagonalReflection_mul_self`: the diagonal reflection is an involution.
* `TauCeti.exists_eq_mul_orthogonalDiagonalReflection`: an orthogonal matrix of determinant `-1`
  is one of determinant `1` times a diagonal reflection.
* `Matrix.permMatrix_mem_orthogonalGroup`: a permutation matrix is orthogonal.
* `Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec`: a matrix is orthogonal exactly when it
  preserves the dot product.
* `Matrix.sum_mulVec_sq_of_mem_orthogonalGroup`: an orthogonal matrix preserves `∑ xᵢ²`.
* `Matrix.col_dotProduct_col_of_mem_orthogonalGroup`: the columns of an orthogonal matrix are
  orthonormal.
* `Matrix.coe_orthogonalGroup_inv`, `Matrix.coe_specialOrthogonalGroup_inv`: the inverse of an
  orthogonal matrix is its transpose.
* `Matrix.GeneralLinearGroup.mem_unitarySubgroup_iff_mem_orthogonalGroup`: for a trivial star
  operation, the unitary elements of `GL n R` are the orthogonal matrices.
* `Matrix.GeneralLinearGroup.det_eq_one_or_neg_one_of_mem_unitarySubgroup`: over a ring without
  zero divisors with trivial star, a unitary element of `GL n R` has determinant `1` or `-1`.
-/

public section

namespace TauCeti

/-- A scalar matrix preserving the standard symmetric form has scalar a square root of one,
provided the index type is nonempty: the orthogonality relation reads `c ^ 2 • 1 = 1`. -/
theorem sq_eq_one_of_smul_one_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {R : Type*} [CommRing R] {c : R}
    (h : c • (1 : Matrix n n R) ∈ Matrix.orthogonalGroup n R) : c ^ 2 = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff] at h
  have hentry := congrFun (congrFun h (Classical.arbitrary n)) (Classical.arbitrary n)
  simpa [sq] using hentry

/-- The determinant of an orthogonal matrix squares to one: the orthogonality relation
`Aᵀ * A = 1` gives `det A * det A = 1`. -/
theorem det_mul_self_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] {A : Matrix n n R} (hA : A ∈ Matrix.orthogonalGroup n R) :
    A.det * A.det = 1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff n R).1 hA)
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h

/-- Over a ring without zero divisors, the determinant of an orthogonal matrix is `1` or `-1`, since
`det A * det A = 1` (`TauCeti.det_mul_self_of_mem_orthogonalGroup`). -/
theorem det_eq_one_or_neg_one_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [NoZeroDivisors R] {A : Matrix n n R}
    (hA : A ∈ Matrix.orthogonalGroup n R) : A.det = 1 ∨ A.det = -1 :=
  mul_self_eq_one_iff.1 (det_mul_self_of_mem_orthogonalGroup hA)

section DiagonalReflection

variable {n : Type*} [Fintype n] [DecidableEq n] (R : Type*) [CommRing R]

/-- The diagonal reflection negating the coordinate `i`: the diagonal matrix with entry `-1` at
`i` and `1` elsewhere, an orthogonal matrix of determinant `-1`
(`TauCeti.det_orthogonalDiagonalReflection`). -/
def orthogonalDiagonalReflection (i : n) : Matrix.orthogonalGroup n R :=
  ⟨Matrix.diagonal (Function.update 1 i (-1)), by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [hj]⟩

/-- The diagonal reflection negating the coordinate `i` has underlying matrix the diagonal matrix
with entry `-1` at `i` and `1` elsewhere. -/
@[simp]
theorem coe_orthogonalDiagonalReflection (i : n) :
    (orthogonalDiagonalReflection R i : Matrix n n R) =
      Matrix.diagonal (Function.update 1 i (-1)) :=
  (rfl)

/-- The diagonal reflection negating one coordinate has determinant `-1`. -/
theorem det_orthogonalDiagonalReflection (i : n) :
    (orthogonalDiagonalReflection R i : Matrix n n R).det = -1 := by
  rw [coe_orthogonalDiagonalReflection, Matrix.det_diagonal,
    Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp

/-- The diagonal reflection negating one coordinate is an involution. -/
@[simp]
theorem orthogonalDiagonalReflection_mul_self (i : n) :
    orthogonalDiagonalReflection R i * orthogonalDiagonalReflection R i = 1 := by
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, coe_orthogonalDiagonalReflection, Matrix.diagonal_mul_diagonal,
    Submonoid.coe_one, ← Matrix.diagonal_one]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

variable {R} in
/-- An orthogonal matrix of determinant `-1` is an orthogonal matrix of determinant `1` followed by
the diagonal reflection negating the coordinate `i`. -/
theorem exists_eq_mul_orthogonalDiagonalReflection {g : Matrix.orthogonalGroup n R}
    (hg : (g : Matrix n n R).det = -1) (i : n) :
    ∃ r : Matrix.orthogonalGroup n R, (r : Matrix n n R).det = 1 ∧
      g = r * orthogonalDiagonalReflection R i := by
  refine ⟨g * orthogonalDiagonalReflection R i, ?_, by
    rw [mul_assoc, orthogonalDiagonalReflection_mul_self, mul_one]⟩
  rw [Submonoid.coe_mul, Matrix.det_mul, hg, det_orthogonalDiagonalReflection, neg_one_mul,
    neg_neg]

end DiagonalReflection

end TauCeti

namespace Matrix

/-- A permutation matrix is orthogonal. This is `Matrix.permMatrix_mem_unitary` for the
trivial star operation `starRingOfComm`, which defines `Matrix.orthogonalGroup`. -/
theorem permMatrix_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n] (R : Type*)
    [CommRing R] (σ : Equiv.Perm n) : σ.permMatrix R ∈ orthogonalGroup n R :=
  letI := starRingOfComm (R := R)
  permMatrix_mem_unitary σ

/-- A square matrix is orthogonal exactly when it preserves the dot product. -/
theorem mem_orthogonalGroup_iff_dotProduct_mulVec {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} :
    A ∈ orthogonalGroup n R ↔ ∀ x y, (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [mem_orthogonalGroup_iff']
  refine ⟨fun h x y => ?_, fun h => Matrix.ext fun i j => ?_⟩
  · rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
  · have hij := h (Pi.single i 1) (Pi.single j 1)
    simp only [mulVec_single_one, single_dotProduct, one_mul] at hij
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [dotProduct, Pi.single_apply, eq_comm] using hij

/-- An orthogonal matrix preserves the sum of squares `∑ xᵢ²`. -/
theorem sum_mulVec_sq_of_mem_orthogonalGroup {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} (hA : A ∈ orthogonalGroup n R) (x : n → R) :
    ∑ i, (A *ᵥ x) i ^ 2 = ∑ i, x i ^ 2 := by
  simpa [dotProduct, sq] using mem_orthogonalGroup_iff_dotProduct_mulVec.mp hA x x

/-- The columns of an orthogonal matrix are orthonormal for the dot product: the dot product of
columns `i` and `j` is the `(i, j)` entry of the identity matrix. -/
theorem col_dotProduct_col_of_mem_orthogonalGroup {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} (hA : A ∈ orthogonalGroup n R) (i j : n) :
    A.col i ⬝ᵥ A.col j = (1 : Matrix n n R) i j := by
  rw [← (mem_orthogonalGroup_iff' _ _).1 hA, mul_apply']
  rfl

/-- The inverse of an orthogonal matrix is its transpose. This is not a simp lemma: the simp normal
form of `↑A⁻¹` is `star ↑A`, by `Matrix.UnitaryGroup.inv_val`. -/
theorem coe_orthogonalGroup_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : orthogonalGroup n R) :
    ((A⁻¹ : orthogonalGroup n R) : Matrix n n R) = (A : Matrix n n R)ᵀ :=
  left_inv_eq_right_inv (congrArg Subtype.val (inv_mul_cancel A))
    ((mem_orthogonalGroup_iff _ _).1 A.property)

/-- The inclusion `SO(n) →* O(n)` of the special orthogonal group into the orthogonal group.
Mathlib defines `Matrix.orthogonalGroup` and `Matrix.specialOrthogonalGroup` as abbreviations for
`Matrix.unitaryGroup` and `Matrix.specialUnitaryGroup` under the trivial star `starRingOfComm`, so
this is `Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup` for that star. It leaves the
underlying matrix unchanged (`Matrix.specialOrthogonalGroup.coe_toOrthogonalGroup`). -/
def specialOrthogonalGroup.toOrthogonalGroup {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] : specialOrthogonalGroup n R →* orthogonalGroup n R :=
  letI := starRingOfComm (R := R)
  Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup

@[simp]
theorem specialOrthogonalGroup.coe_toOrthogonalGroup {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : specialOrthogonalGroup n R) :
    (specialOrthogonalGroup.toOrthogonalGroup A : Matrix n n R) = A := by
  let := starRingOfComm (R := R)
  exact Submonoid.coe_inclusion specialUnitaryGroup_le_unitaryGroup A

/-- The inverse of a special orthogonal matrix is its transpose. -/
@[simp]
theorem coe_specialOrthogonalGroup_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : specialOrthogonalGroup n R) :
    ((A⁻¹ : specialOrthogonalGroup n R) : Matrix n n R) = (A : Matrix n n R)ᵀ := by
  rw [← specialOrthogonalGroup.coe_toOrthogonalGroup A⁻¹, map_inv, coe_orthogonalGroup_inv,
    specialOrthogonalGroup.coe_toOrthogonalGroup]

end Matrix

namespace Matrix.GeneralLinearGroup

/-- For a trivial star operation, the unitary elements of `GL n R` are the orthogonal matrices. -/
theorem mem_unitarySubgroup_iff_mem_orthogonalGroup {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] [TrivialStar R] {M : GL n R} :
    M ∈ unitarySubgroup (GL n R) ↔ (M : Matrix n n R) ∈ orthogonalGroup n R := by
  rw [mem_orthogonalGroup_iff, ← conjTranspose_eq_transpose_of_trivial]
  simp [Units.unitary_eq, mem_unitaryGroup_iff, star_eq_conjTranspose]

/-- Over a ring without zero divisors with trivial star, a unitary element of `GL n R` (an element
of `O(n)`) has determinant `1` or `-1`. -/
theorem det_eq_one_or_neg_one_of_mem_unitarySubgroup {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [NoZeroDivisors R] [StarRing R] [TrivialStar R] {g : GL n R}
    (hg : g ∈ unitarySubgroup (GL n R)) :
    (g : Matrix n n R).det = 1 ∨ (g : Matrix n n R).det = -1 :=
  TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup
    (mem_unitarySubgroup_iff_mem_orthogonalGroup.1 hg)

end Matrix.GeneralLinearGroup
