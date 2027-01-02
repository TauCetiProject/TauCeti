/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Scalar, diagonal and determinant facts for orthogonal matrices

A diagonal matrix is orthogonal if and only if every diagonal entry squares to `1`
(`Matrix.diagonal_mem_orthogonalGroup_iff`). Consequently, over a nonempty index type, a scalar
matrix `c • 1` is orthogonal if and only if `c ^ 2 = 1`
(`Matrix.smul_one_mem_orthogonalGroup_iff`); for an empty index type every scalar qualifies.

Over a ring without zero divisors an orthogonal matrix has determinant `1` or `-1`, and both values
occur as soon as the index type is nonempty: the diagonal reflection negating one coordinate is an
orthogonal involution of determinant `-1`.

Permutation matrices are orthogonal, and a matrix is orthogonal if and only if it preserves the dot
product. The columns of an orthogonal matrix are orthonormal for the dot product. The special
orthogonal group injects into the orthogonal group as a monoid hom whose range is the
determinant-`1` orthogonal matrices, and in both groups the inverse is the transpose. For a trivial
star operation, unitary matrices—and in particular unitary elements of the general linear
group—coincide with orthogonal matrices.

## Main definitions

* `TauCeti.orthogonalDiagonalReflection`: the diagonal orthogonal matrix negating one coordinate.
* `Matrix.specialOrthogonalGroup.toOrthogonalGroup`: the inclusion `SO(n) →* O(n)`.

## Main declarations

* `Matrix.diagonal_mem_orthogonalGroup_iff`: a diagonal matrix is orthogonal iff every diagonal
  entry squares to `1`.
* `Matrix.smul_one_mem_orthogonalGroup_iff`: over a nonempty index type, `c • 1` is orthogonal iff
  `c ^ 2 = 1`.
* `Matrix.permMatrix_mem_orthogonalGroup`: a permutation matrix is orthogonal.
* `Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec`: a matrix is orthogonal iff it preserves the
  dot product.
* `Matrix.sum_mulVec_sq_of_mem_orthogonalGroup`: an orthogonal matrix preserves `∑ xᵢ²`.
* `Matrix.col_dotProduct_col_of_mem_orthogonalGroup`: the columns of an orthogonal matrix are
  orthonormal.
* `Matrix.coe_orthogonalGroup_inv`, `Matrix.coe_specialOrthogonalGroup_inv`: the inverse of an
  orthogonal matrix is its transpose.
* `Matrix.specialOrthogonalGroup.toOrthogonalGroup_injective` and
  `Matrix.specialOrthogonalGroup.mem_range_toOrthogonalGroup_iff`: `SO(n) →* O(n)` is injective
  with range the orthogonal matrices of determinant `1`.
* `Matrix.mem_unitaryGroup_iff_mem_orthogonalGroup`: for a trivial star operation, unitary
  matrices are orthogonal matrices.
* `TauCeti.det_mul_self_of_mem_orthogonalGroup`: the determinant of an orthogonal matrix squares to
  `1`.
* `TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup`: the determinant of an orthogonal matrix
  is `1` or `-1`.
* `TauCeti.det_orthogonalDiagonalReflection`: the diagonal reflection has determinant `-1`.
* `TauCeti.orthogonalDiagonalReflection_mul_self` and `TauCeti.inv_orthogonalDiagonalReflection`:
  the diagonal reflection is an involution and its own inverse.
* `TauCeti.exists_eq_mul_orthogonalDiagonalReflection`: an orthogonal matrix of determinant `-1`
  is one of determinant `1` times a diagonal reflection.
* `Matrix.GeneralLinearGroup.mem_unitarySubgroup_iff_mem_orthogonalGroup`: for a trivial star
  operation, the unitary elements of `GL n R` are the orthogonal matrices.
* `Matrix.GeneralLinearGroup.det_eq_one_or_neg_one_of_mem_unitarySubgroup`: over a ring without
  zero divisors with trivial star, a unitary element of `GL n R` has determinant `1` or `-1`.
* `Matrix.GeneralLinearGroup.finiteIndex_ker_det_comp_unitarySubgroup_subtype`: over such a ring,
  the unitary elements of `GL n R` of determinant `1` have finite index in all unitary elements.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-! ### Diagonal, scalar, and permutation matrices -/

/-- A diagonal matrix is orthogonal if and only if each diagonal entry squares to `1`. -/
@[simp high]
theorem diagonal_mem_orthogonalGroup_iff {d : n → R} :
    diagonal d ∈ orthogonalGroup n R ↔ ∀ i, d i ^ 2 = 1 := by
  rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, diagonal_eq_one,
    funext_iff]
  simp [sq]

/-- Over a nonempty index type, a scalar matrix `c • 1` is orthogonal if and only if
`c ^ 2 = 1`. -/
@[simp]
theorem smul_one_mem_orthogonalGroup_iff [Nonempty n] {c : R} :
    c • (1 : Matrix n n R) ∈ orthogonalGroup n R ↔ c ^ 2 = 1 := by
  rw [smul_one_eq_diagonal, diagonal_mem_orthogonalGroup_iff, forall_const]

variable (R) in
/-- A permutation matrix is orthogonal. -/
theorem permMatrix_mem_orthogonalGroup (σ : Equiv.Perm n) :
    σ.permMatrix R ∈ orthogonalGroup n R :=
  letI := starRingOfComm (R := R)
  permMatrix_mem_unitary σ

/-! ### Dot product preservation and orthonormal columns -/

/-- A square matrix is orthogonal if and only if it preserves the dot product. -/
theorem mem_orthogonalGroup_iff_dotProduct_mulVec {A : Matrix n n R} :
    A ∈ orthogonalGroup n R ↔ ∀ x y, (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [mem_orthogonalGroup_iff']
  refine ⟨fun h x y ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
  · simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, Pi.single_apply, eq_comm] using
      h (Pi.single i 1) (Pi.single j 1)

/-- An orthogonal matrix preserves the sum of squares `∑ xᵢ²`. -/
theorem sum_mulVec_sq_of_mem_orthogonalGroup {A : Matrix n n R} (hA : A ∈ orthogonalGroup n R)
    (x : n → R) : ∑ i, (A *ᵥ x) i ^ 2 = ∑ i, x i ^ 2 := by
  simpa [dotProduct, sq] using mem_orthogonalGroup_iff_dotProduct_mulVec.mp hA x x

/-- The columns of an orthogonal matrix are orthonormal for the dot product: the dot product of
columns `i` and `j` is the `(i, j)` entry of the identity matrix. -/
theorem col_dotProduct_col_of_mem_orthogonalGroup {A : Matrix n n R} (hA : A ∈ orthogonalGroup n R)
    (i j : n) : A.col i ⬝ᵥ A.col j = (1 : Matrix n n R) i j := by
  rw [← (mem_orthogonalGroup_iff' _ _).1 hA, Matrix.mul_apply]
  simp [dotProduct]

/-! ### Inverses and inclusion of `SO(n)` -/

/-- The inverse of an orthogonal matrix is its transpose. This is not a simp lemma: the simp normal
form of `↑A⁻¹` is `star ↑A`, by `Matrix.UnitaryGroup.inv_val`. -/
theorem coe_orthogonalGroup_inv (A : orthogonalGroup n R) :
    ((A⁻¹ : orthogonalGroup n R) : Matrix n n R) = (A : Matrix n n R)ᵀ :=
  left_inv_eq_right_inv (congrArg Subtype.val (inv_mul_cancel A))
    ((mem_orthogonalGroup_iff _ _).1 A.property)

/-- The inclusion `SO(n) →* O(n)` of the special orthogonal group into the orthogonal group. -/
def specialOrthogonalGroup.toOrthogonalGroup :
    specialOrthogonalGroup n R →* orthogonalGroup n R :=
  letI := starRingOfComm (R := R)
  Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup

/-- The inclusion `SO(n) →* O(n)` leaves the underlying matrix unchanged. -/
@[simp]
theorem specialOrthogonalGroup.coe_toOrthogonalGroup (A : specialOrthogonalGroup n R) :
    (specialOrthogonalGroup.toOrthogonalGroup A : Matrix n n R) = A := by
  let := starRingOfComm (R := R)
  exact Submonoid.coe_inclusion specialUnitaryGroup_le_unitaryGroup A

/-- The inclusion `SO(n) →* O(n)` is injective. -/
theorem specialOrthogonalGroup.toOrthogonalGroup_injective :
    Function.Injective (specialOrthogonalGroup.toOrthogonalGroup (n := n) (R := R)) := by
  let := starRingOfComm (R := R)
  exact Submonoid.inclusion_injective specialUnitaryGroup_le_unitaryGroup

/-- An orthogonal matrix lies in the range of `SO(n) →* O(n)` if and only if its determinant
is `1`. -/
theorem specialOrthogonalGroup.mem_range_toOrthogonalGroup_iff {g : orthogonalGroup n R} :
    g ∈ (specialOrthogonalGroup.toOrthogonalGroup (n := n) (R := R)).range ↔
      (g : Matrix n n R).det = 1 :=
  ⟨fun ⟨A, hA⟩ ↦ hA ▸ (coe_toOrthogonalGroup A ▸ (mem_specialOrthogonalGroup_iff.1 A.property).2),
    fun hg ↦ ⟨⟨g, mem_specialOrthogonalGroup_iff.2 ⟨g.property, hg⟩⟩,
      Subtype.ext (coe_toOrthogonalGroup _)⟩⟩

/-- The inverse of a special orthogonal matrix is its transpose. -/
@[simp]
theorem coe_specialOrthogonalGroup_inv (A : specialOrthogonalGroup n R) :
    ((A⁻¹ : specialOrthogonalGroup n R) : Matrix n n R) = (A : Matrix n n R)ᵀ := by
  rw [← specialOrthogonalGroup.coe_toOrthogonalGroup A⁻¹, map_inv, coe_orthogonalGroup_inv,
    specialOrthogonalGroup.coe_toOrthogonalGroup]

/-! ### Comparison with unitary matrices under a trivial star -/

/-- For a trivial star operation, a square matrix is unitary if and only if it is orthogonal. -/
theorem mem_unitaryGroup_iff_mem_orthogonalGroup [StarRing R] [TrivialStar R] {A : Matrix n n R} :
    A ∈ unitaryGroup n R ↔ A ∈ orthogonalGroup n R := by
  rw [mem_unitaryGroup_iff, mem_orthogonalGroup_iff, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

end Matrix

namespace TauCeti

/-! ### Determinant and diagonal reflections -/

section Determinant

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The determinant of an orthogonal matrix squares to `1`. -/
theorem det_mul_self_of_mem_orthogonalGroup {A : Matrix n n R}
    (hA : A ∈ Matrix.orthogonalGroup n R) : A.det * A.det = 1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff n R).1 hA)
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h

/-- Over a ring without zero divisors, the determinant of an orthogonal matrix is `1` or `-1`. -/
theorem det_eq_one_or_neg_one_of_mem_orthogonalGroup [NoZeroDivisors R] {A : Matrix n n R}
    (hA : A ∈ Matrix.orthogonalGroup n R) : A.det = 1 ∨ A.det = -1 :=
  mul_self_eq_one_iff.1 (det_mul_self_of_mem_orthogonalGroup hA)

end Determinant

section DiagonalReflection

variable {n : Type*} [Fintype n] [DecidableEq n] (R : Type*) [CommRing R]

/-- The diagonal reflection negating the coordinate `i`: the diagonal matrix with entry `-1` at
`i` and `1` elsewhere, an orthogonal matrix of determinant `-1`
(`TauCeti.det_orthogonalDiagonalReflection`). -/
def orthogonalDiagonalReflection (i : n) : Matrix.orthogonalGroup n R :=
  ⟨Matrix.diagonal (Function.update 1 i (-1)),
    Matrix.diagonal_mem_orthogonalGroup_iff.2 fun j ↦ by by_cases hj : j = i <;> simp [hj]⟩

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
  simpa [coe_orthogonalDiagonalReflection] using
    (Matrix.mem_orthogonalGroup_iff n R).1 (orthogonalDiagonalReflection R i).property

/-- The diagonal reflection negating one coordinate is its own inverse. -/
@[simp]
theorem inv_orthogonalDiagonalReflection (i : n) :
    (orthogonalDiagonalReflection R i)⁻¹ = orthogonalDiagonalReflection R i :=
  inv_eq_of_mul_eq_one_left (orthogonalDiagonalReflection_mul_self R i)

variable {R} in
/-- An orthogonal matrix of determinant `-1` is an orthogonal matrix of determinant `1` times the
diagonal reflection negating the coordinate `i`. -/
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

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] [TrivialStar R]

/-- For a trivial star operation, the unitary elements of `GL n R` are the orthogonal matrices. -/
theorem mem_unitarySubgroup_iff_mem_orthogonalGroup {M : GL n R} :
    M ∈ unitarySubgroup (GL n R) ↔ (M : Matrix n n R) ∈ orthogonalGroup n R :=
  TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.trans
    mem_unitaryGroup_iff_mem_orthogonalGroup

/-- Over a ring without zero divisors with trivial star, a unitary element of `GL n R` has
determinant `1` or `-1`. -/
theorem det_eq_one_or_neg_one_of_mem_unitarySubgroup [NoZeroDivisors R] {g : GL n R}
    (hg : g ∈ unitarySubgroup (GL n R)) :
    (g : Matrix n n R).det = 1 ∨ (g : Matrix n n R).det = -1 :=
  TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup
    (mem_unitarySubgroup_iff_mem_orthogonalGroup.1 hg)

/-- Over a ring without zero divisors with trivial star, the elements of determinant `1` have finite
index in the unitary subgroup of `GL n R`: over `ℝ`, `SO(n)` has finite index in `O(n)`. -/
theorem finiteIndex_ker_det_comp_unitarySubgroup_subtype [NoZeroDivisors R] :
    ((det (n := n) (R := R)).comp (unitarySubgroup (GL n R)).subtype).ker.FiniteIndex := by
  have : Finite ((det (n := n) (R := R)).comp (unitarySubgroup (GL n R)).subtype).range := by
    refine Set.Finite.subset (Set.toFinite {1, -1}) ?_
    rintro _ ⟨g, rfl⟩
    exact (det_eq_one_or_neg_one_of_mem_unitarySubgroup g.property).imp Units.ext Units.ext
  infer_instance

end Matrix.GeneralLinearGroup
