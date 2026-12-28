/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import TauCeti.Data.Matrix.Basis
import Mathlib.Algebra.GroupWithZero.Pi
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Matrix units in `CStarMatrix`

This file develops matrix-unit identities for `CStarMatrix`:

* `CStarMatrix.ofMatrix_single_mul_ofMatrix_single_same`,
  `CStarMatrix.ofMatrix_single_mul_ofMatrix_single_of_ne`,
  `CStarMatrix.ofMatrix_single_mul_mul_ofMatrix_single`,
  `CStarMatrix.conjTranspose_ofMatrix_single`, `CStarMatrix.star_ofMatrix_single`,
  `CStarMatrix.isIdempotentElem_ofMatrix_single_one`,
  `CStarMatrix.sum_ofMatrix_single_one`, `CStarMatrix.eq_sum_ofMatrix_single`,
  `CStarMatrix.eq_sum_smul_ofMatrix_single_one`, and their `Pi.single` product forms
  `CStarMatrix.piSingle_ofMatrix_single_mul_same`,
  `CStarMatrix.piSingle_ofMatrix_single_mul_of_ne`, `CStarMatrix.star_piSingle_ofMatrix_single`,
  `CStarMatrix.piSingle_one_eq_sum_ofMatrix_single`,
  `CStarMatrix.eq_sum_piSingle_ofMatrix_single`, and
  `CStarMatrix.eq_sum_smul_piSingle_ofMatrix_single_one`: matrix-unit multiplication, adjoint, and
  spanning identities for C⋆-matrices and their products.
* `CStarMatrix.conjTranspose_ofMatrix_updateRow_zero_mul_self` and
  `CStarMatrix.ofMatrix_updateRow_zero_mul_conjTranspose_self`: the products `R⋆ R = [vⱼ⋆ vₖ]`
  and `R R⋆ = (∑ⱼ vⱼ vⱼ⋆) eᵢᵢ` for the C⋆-matrix `R` whose only nonzero row is `v`, in row `i`.
* `CStarMatrix.matrixUnit`: the matrix units `e_ij` of `M_n(ℂ)`, with
  `CStarMatrix.ofMatrix_symm_matrixUnit`, `CStarMatrix.eq_sum_smul_matrixUnit`,
  `CStarMatrix.star_matrixUnit`,
  `CStarMatrix.matrixUnit_mul_matrixUnit`, `CStarMatrix.isStarProjection_matrixUnit` (`e_ii` is a
  projection), `CStarMatrix.norm_matrixUnit`: `‖e_ij‖ = 1`, and
  `CStarMatrix.ofMatrix_of_matrixUnit_nonneg`: the block matrix `[e_ij]_ij` is positive.
* `CStarMatrix.singleNonUnitalStarAlgHom`: the corner embedding `a ↦ a eᵢᵢ` of a complex star
  algebra into its C⋆-matrices, as a star homomorphism, with the entries
  `CStarMatrix.singleNonUnitalStarAlgHom_apply_apply` and the entries of its compressions
  `X⋆ (a eᵢᵢ) X` (`CStarMatrix.star_mul_singleNonUnitalStarAlgHom_mul_apply`); it commutes with
  entrywise star homomorphisms (`CStarMatrix.mapₙₐ_comp_singleNonUnitalStarAlgHom`).
-/

public section

open Matrix

namespace CStarMatrix

section MatrixUnits

variable {n A : Type*}

/-- Multiplying two C⋆-matrix units with matching inner index yields a matrix unit with the product
of their entries. -/
theorem ofMatrix_single_mul_ofMatrix_single_same {l m k : Type*} [Fintype m]
    [DecidableEq l] [DecidableEq m] [DecidableEq k] [NonUnitalNonAssocSemiring A]
    (i : l) (j : m) (p : k) (c d : A) :
    ofMatrix (Matrix.single i j c) * ofMatrix (Matrix.single j p d) =
      ofMatrix (Matrix.single i p (c * d)) :=
  ofMatrix.symm.injective (by simp)

/-- Multiplying two C⋆-matrix units with distinct inner indices yields zero. -/
theorem ofMatrix_single_mul_ofMatrix_single_of_ne {l m k : Type*} [Fintype m]
    [DecidableEq l] [DecidableEq m] [DecidableEq k] [NonUnitalNonAssocSemiring A]
    (i : l) {j j' : m} (h : j ≠ j') (p : k) (c d : A) :
    ofMatrix (Matrix.single i j c) * ofMatrix (Matrix.single j' p d) = 0 :=
  ofMatrix.symm.injective (by simp [h])

/-- Sandwiching a C⋆-matrix between two matrix units extracts the `(i', j')` entry. -/
theorem ofMatrix_single_mul_mul_ofMatrix_single {l m k o : Type*} [Fintype m] [Fintype k]
    [DecidableEq l] [DecidableEq m] [DecidableEq k] [DecidableEq o]
    [NonUnitalNonAssocSemiring A] (i : l) (i' : m) (j' : k) (j : o) (a : A)
    (M : CStarMatrix m k A) (b : A) :
    ofMatrix (Matrix.single i i' a) * M * ofMatrix (Matrix.single j' j b) =
      ofMatrix (Matrix.single i j (a * M i' j' * b)) :=
  ofMatrix.symm.injective (by simp)

/-- Every diagonal unit C⋆-matrix unit `ofMatrix (Matrix.single p p 1)` is idempotent. -/
theorem isIdempotentElem_ofMatrix_single_one [Fintype n] [DecidableEq n] [NonAssocSemiring A]
    (p : n) :
    IsIdempotentElem (ofMatrix (Matrix.single p p (1 : A))) := by
  rw [IsIdempotentElem, ofMatrix_single_mul_ofMatrix_single_same, mul_one]

/-- The conjugate transpose of a C⋆-matrix unit swaps its indices and applies `star` to the
entry. -/
theorem conjTranspose_ofMatrix_single {m : Type*} [DecidableEq m] [DecidableEq n]
    [AddMonoid A] [StarAddMonoid A] (i : m) (j : n) (a : A) :
    (ofMatrix (Matrix.single i j a)).conjTranspose = ofMatrix (Matrix.single j i (star a)) :=
  ofMatrix.symm.injective (by simp)

/-- The star of a square C⋆-matrix unit swaps its indices and applies `star` to the entry. -/
@[simp]
theorem star_ofMatrix_single [DecidableEq n] [AddMonoid A] [StarAddMonoid A]
    (i j : n) (a : A) :
    star (ofMatrix (Matrix.single i j a)) = ofMatrix (Matrix.single j i (star a)) :=
  conjTranspose_ofMatrix_single i j a

/-- The identity C⋆-matrix is the sum of the diagonal unit matrix units. -/
theorem sum_ofMatrix_single_one [Fintype n] [DecidableEq n] [AddCommMonoid A] [One A] :
    ∑ i : n, ofMatrix (Matrix.single i i (1 : A)) = (1 : CStarMatrix n n A) :=
  ofMatrix.symm.injective (by simp [Matrix.sum_single_one])

/-- Every C⋆-matrix expands as the sum of its entrywise matrix units. -/
theorem eq_sum_ofMatrix_single {m : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [AddCommMonoid A] (M : CStarMatrix m n A) :
    M = ∑ i : m, ∑ j : n, ofMatrix (Matrix.single i j (M i j)) :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_sum, Equiv.symm_apply_apply]
    exact Matrix.matrix_eq_sum_single (ofMatrix.symm M)

/-- Every C⋆-matrix over a semiring expands as a linear combination of the unit matrix units
`ofMatrix (Matrix.single i j 1)`. -/
theorem eq_sum_smul_ofMatrix_single_one {m : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Semiring A] (M : CStarMatrix m n A) :
    M = ∑ i : m, ∑ j : n, M i j • ofMatrix (Matrix.single i j (1 : A)) := by
  conv_lhs => rw [eq_sum_ofMatrix_single M]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [smul_eq_mul]

/-- For the C⋆-matrix `R` whose only nonzero row is `v`, `R⋆ R = [vⱼ⋆ vₖ]`. -/
theorem conjTranspose_ofMatrix_updateRow_zero_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    [NonUnitalNonAssocSemiring A] [StarAddMonoid A] (i : m) (v : n → A) :
    (ofMatrix (updateRow (0 : Matrix m n A) i v)).conjTranspose *
        ofMatrix (updateRow (0 : Matrix m n A) i v) = ofMatrix (vecMulVec (star v) v) := by
  ext j k
  simp [CStarMatrix.mul_apply, updateRow_apply, vecMulVec_apply, apply_ite]

/-- For the C⋆-matrix `R` whose only nonzero row is `v`, in row `i`, `R R⋆ = (∑ⱼ vⱼ vⱼ⋆) eᵢᵢ`. -/
theorem ofMatrix_updateRow_zero_mul_conjTranspose_self {m : Type*} [DecidableEq m] [Fintype n]
    [NonUnitalNonAssocSemiring A] [StarAddMonoid A] (i : m) (v : n → A) :
    ofMatrix (updateRow (0 : Matrix m n A) i v) *
        (ofMatrix (updateRow (0 : Matrix m n A) i v)).conjTranspose =
      ofMatrix (Matrix.single i i (∑ j, v j * star (v j))) := by
  ext p q
  by_cases hp : p = i <;> by_cases hq : q = i <;>
    simp [CStarMatrix.mul_apply, updateRow_apply, hp, hq, eq_comm (a := i)]

/-- Multiplying two single-block C⋆-matrix units in the same coordinate `i` with matching inner
index `b` yields a single-block matrix unit with the product of their entries. -/
@[simp]
theorem piSingle_ofMatrix_single_mul_same {ι : Type*} [DecidableEq ι] {n : ι → Type*}
    [∀ i, Fintype (n i)] [NonUnitalNonAssocSemiring A] (i : ι) [DecidableEq (n i)]
    (a b c : n i) (x y : A) :
    (Pi.single i (ofMatrix (Matrix.single a b x)) : ∀ i', CStarMatrix (n i') (n i') A) *
      Pi.single i (ofMatrix (Matrix.single b c y)) =
      Pi.single i (ofMatrix (Matrix.single a c (x * y))) := by
  rw [← Pi.single_mul, ofMatrix_single_mul_ofMatrix_single_same]

/-- Multiplying two single-block C⋆-matrix units in the same coordinate `i` with distinct inner
indices yields zero. -/
@[simp]
theorem piSingle_ofMatrix_single_mul_of_ne {ι : Type*} [DecidableEq ι] {n : ι → Type*}
    [∀ i, Fintype (n i)] [NonUnitalNonAssocSemiring A] (i : ι) [DecidableEq (n i)]
    (a : n i) {b b' : n i} (h : b ≠ b') (c : n i) (x y : A) :
    (Pi.single i (ofMatrix (Matrix.single a b x)) : ∀ i', CStarMatrix (n i') (n i') A) *
      Pi.single i (ofMatrix (Matrix.single b' c y)) = 0 := by
  rw [← Pi.single_mul, ofMatrix_single_mul_ofMatrix_single_of_ne a h c x y, Pi.single_zero]

/-- The star of a single-block C⋆-matrix unit swaps its matrix indices and applies `star` to its
entry. -/
theorem star_piSingle_ofMatrix_single {ι : Type*} [DecidableEq ι] {n : ι → Type*}
    [AddMonoid A] [StarAddMonoid A] (i : ι) [DecidableEq (n i)] (p q : n i) (a : A) :
    star (Pi.single i (ofMatrix (Matrix.single p q a)) :
        ∀ i', CStarMatrix (n i') (n i') A) =
      Pi.single i (ofMatrix (Matrix.single q p (star a))) := by
  simp

/-- The `i`-th block identity in a product of C⋆-matrix algebras is the sum of the diagonal unit
single-block matrix units at coordinate `i`. -/
theorem piSingle_one_eq_sum_ofMatrix_single {ι : Type*} [DecidableEq ι] {n : ι → Type*}
    [AddCommMonoid A] [One A] (i : ι) [Fintype (n i)] [DecidableEq (n i)] :
    (Pi.single i (1 : CStarMatrix (n i) (n i) A) : ∀ i', CStarMatrix (n i') (n i') A) =
      ∑ q : n i, Pi.single i (ofMatrix (Matrix.single q q (1 : A))) := by
  rw [← sum_ofMatrix_single_one]
  exact map_sum (AddMonoidHom.single (fun i' ↦ CStarMatrix (n i') (n i') A) i) _ _

/-- Every element of a finite product of C⋆-matrix algebras expands as a sum of single-block matrix
units. -/
theorem eq_sum_piSingle_ofMatrix_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [AddCommMonoid A]
    (x : ∀ i, CStarMatrix (n i) (n i) A) :
    x = ∑ i : ι, ∑ p : n i, ∑ q : n i,
      Pi.single i (ofMatrix (Matrix.single p q (x i p q))) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← AddMonoidHom.single_apply (f := fun i' ↦ CStarMatrix (n i') (n i') A)]
  conv_lhs => rw [eq_sum_ofMatrix_single (x i)]
  simp only [map_sum]

/-- Every element of a finite product of C⋆-matrix algebras over a semiring expands as a linear
combination of the unit single-block matrix units
`Pi.single i (ofMatrix (Matrix.single p q 1))`. -/
theorem eq_sum_smul_piSingle_ofMatrix_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [Semiring A]
    (x : ∀ i, CStarMatrix (n i) (n i) A) :
    x = ∑ i : ι, ∑ p : n i, ∑ q : n i,
      x i p q • (Pi.single i (ofMatrix (Matrix.single p q (1 : A))) :
        ∀ i', CStarMatrix (n i') (n i') A) := by
  conv_lhs => rw [eq_sum_piSingle_ofMatrix_single x]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Pi.single_smul, smul_of, Matrix.smul_single, smul_eq_mul, mul_one]

end MatrixUnits

section MatrixUnit

variable {n : Type*} [DecidableEq n]

/-- The matrix unit `e_ij` of `M_n(ℂ)`, with entry `1` at `(i, j)` and `0` elsewhere. -/
def matrixUnit (i j : n) : CStarMatrix n n ℂ :=
  ofMatrix (Matrix.single i j 1)

/-- Reading `e_ij` as an ordinary matrix gives `Matrix.single i j 1`. -/
@[simp]
theorem ofMatrix_symm_matrixUnit (i j : n) :
    ofMatrix.symm (matrixUnit i j) = Matrix.single i j 1 :=
  (rfl)

/-- The entries of `e_ij`. -/
theorem matrixUnit_apply (i j k l : n) :
    matrixUnit i j k l = if i = k ∧ j = l then 1 else 0 := by
  simp [matrixUnit, Matrix.single_apply]

/-- The `(i, j)` entry of `e_ij` is `1`. -/
@[simp]
theorem matrixUnit_apply_same (i j : n) : matrixUnit i j i j = 1 := by
  simp [matrixUnit_apply]

/-- The entries of `e_ij` away from `(i, j)` vanish. -/
@[simp]
theorem matrixUnit_apply_of_ne {i j k l : n} (h : ¬(i = k ∧ j = l)) : matrixUnit i j k l = 0 := by
  simp [matrixUnit_apply, h]

/-- The adjoint of `e_ij` is `e_ji`. -/
@[simp]
theorem star_matrixUnit (i j : n) : star (matrixUnit i j) = matrixUnit j i := by
  ext r s
  simp [matrixUnit_apply, star_apply, and_comm, apply_ite]

variable [Fintype n]

/-- A matrix over `ℂ` expands in the matrix units as `M = ∑ Mᵢⱼ e_ij`. -/
theorem eq_sum_smul_matrixUnit (M : CStarMatrix n n ℂ) :
    M = ∑ i, ∑ j, M i j • matrixUnit i j :=
  eq_sum_smul_ofMatrix_single_one M

/-- The diagonal matrix units sum to `1`. -/
theorem sum_matrixUnit_self : ∑ i, matrixUnit i i = (1 : CStarMatrix n n ℂ) := by
  conv_rhs => rw [eq_sum_smul_matrixUnit 1]
  simp [one_apply, ite_smul]

/-- A linear map out of the complex matrices is determined by its values on the matrix units:
`φ M = ∑ Mᵢⱼ φ(e_ij)`. -/
theorem map_eq_sum_smul_matrixUnit {E F : Type*} [AddCommMonoid E] [Module ℂ E]
    [FunLike F (CStarMatrix n n ℂ) E] [LinearMapClass F ℂ (CStarMatrix n n ℂ) E] (φ : F)
    (M : CStarMatrix n n ℂ) : φ M = ∑ i, ∑ j, M i j • φ (matrixUnit i j) := by
  conv_lhs => rw [eq_sum_smul_matrixUnit M]
  simp only [map_sum, map_smul]

/-- `e_ij` is the image of `Matrix.single i j 1` under `CStarMatrix.ofMatrixStarAlgEquiv`. -/
theorem matrixUnit_eq_ofMatrixStarAlgEquiv (i j : n) :
    matrixUnit i j = ofMatrixStarAlgEquiv (Matrix.single i j 1) :=
  (rfl)

/-- Matrix units multiply as `e_ij e_jk = e_ik`. -/
@[simp]
theorem matrixUnit_mul_matrixUnit (i j k : n) :
    matrixUnit i j * matrixUnit j k = matrixUnit i k := by
  rw [matrixUnit_eq_ofMatrixStarAlgEquiv, matrixUnit_eq_ofMatrixStarAlgEquiv,
    matrixUnit_eq_ofMatrixStarAlgEquiv, ← map_mul, single_mul_single_same, one_mul]

/-- Matrix units multiply as `e_ij e_kl = 0` when `j ≠ k`. -/
@[simp]
theorem matrixUnit_mul_matrixUnit_of_ne (i : n) {j k : n} (l : n) (h : j ≠ k) :
    matrixUnit i j * matrixUnit k l = 0 := by
  rw [matrixUnit_eq_ofMatrixStarAlgEquiv, matrixUnit_eq_ofMatrixStarAlgEquiv, ← map_mul,
    single_mul_single_of_ne _ _ _ _ h, map_zero]

/-- The diagonal matrix unit `e_ii` is a self-adjoint idempotent. -/
theorem isStarProjection_matrixUnit (i : n) : IsStarProjection (matrixUnit i i) :=
  ⟨matrixUnit_mul_matrixUnit i i i, star_matrixUnit i i⟩

open scoped ComplexOrder in
/-- A matrix unit has norm one: `e_jj` is a nonzero projection and `e_ij⋆ e_ij = e_jj`. -/
@[simp]
theorem norm_matrixUnit (i j : n) : ‖matrixUnit i j‖ = 1 := by
  have hp : ‖matrixUnit j j‖ = 1 :=
    (isStarProjection_matrixUnit j).norm_eq_one
      fun h0 => by simpa using congrFun (congrFun h0 j) j
  have h := CStarRing.norm_star_mul_self (x := matrixUnit i j)
  rw [star_matrixUnit, matrixUnit_mul_matrixUnit, hp] at h
  nlinarith [norm_nonneg (matrixUnit i j)]

open scoped ComplexOrder in
/-- The block matrix `[e_ij]_ij` of the matrix units of `M_n(ℂ)` is positive. Flattened, it is the
outer product of the vector `∑ i, e_i ⊗ e_i` with itself. -/
theorem ofMatrix_of_matrixUnit_nonneg :
    0 ≤ ofMatrix (Matrix.of fun i j => matrixUnit i j : Matrix n n (CStarMatrix n n ℂ)) := by
  let w : n × n → ℂ := fun p => if p.1 = p.2 then 1 else 0
  rw [← map_le_map_iff (compStarAlgEquiv ℂ n n ℂ), map_zero, nonneg_iff_posSemidef]
  convert Matrix.posSemidef_vecMulVec_self_star w using 1
  ext p q
  simp only [w, ofMatrix_symm_apply, compStarAlgEquiv_apply,
    ofMatrix_apply, Matrix.of_apply, matrixUnit_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  split_ifs <;> simp_all

end MatrixUnit

end CStarMatrix

/-! ### Corner embeddings -/

namespace CStarMatrix

variable (A : Type*) {n : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
  [Fintype n] [DecidableEq n]

/-- The corner embedding `a ↦ a eᵢᵢ` of a complex star algebra into its C⋆-matrices, as a star
homomorphism. -/
def singleNonUnitalStarAlgHom (i : n) : A →⋆ₙₐ[ℂ] CStarMatrix n n A :=
  ofMatrixStarAlgEquiv.toNonUnitalStarAlgHom.comp (Matrix.singleNonUnitalStarAlgHom ℂ A i)

@[simp]
theorem singleNonUnitalStarAlgHom_apply (i : n) (a : A) :
    singleNonUnitalStarAlgHom A i a = ofMatrix (single i i a) :=
  congrArg ofMatrix (Matrix.singleNonUnitalStarAlgHom_apply ℂ A i a)

/-- The corner embedding into C⋆-matrices is the corner embedding into matrices followed by
`CStarMatrix.ofMatrixStarAlgEquiv`. -/
theorem singleNonUnitalStarAlgHom_eq_comp (i : n) :
    singleNonUnitalStarAlgHom A i =
      ofMatrixStarAlgEquiv.toNonUnitalStarAlgHom.comp (Matrix.singleNonUnitalStarAlgHom ℂ A i) :=
  (rfl)

variable {A}

/-- The entries of the corner embedding `a ↦ a eᵢᵢ`. -/
theorem singleNonUnitalStarAlgHom_apply_apply (i : n) (a : A) (j k : n) :
    singleNonUnitalStarAlgHom A i a j k = if i = j ∧ i = k then a else 0 := by
  rw [singleNonUnitalStarAlgHom_apply, ofMatrix_apply, Matrix.single_apply]

/-- Compressing the corner matrix `a eᵢᵢ` by a matrix `X` only sees row `i` of `X`: the entries
of `X⋆ (a eᵢᵢ) X` are `(X i j)⋆ a (X i k)`. -/
theorem star_mul_singleNonUnitalStarAlgHom_mul_apply (X : CStarMatrix n n A) (i : n) (a : A)
    (j k : n) :
    (star X * singleNonUnitalStarAlgHom A i a * X) j k = star (X i j) * a * X i k := by
  simp [mul_apply, star_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul,
    Finset.sum_ite_eq]

/-- Applying a star homomorphism entrywise commutes with the corner embedding `a ↦ a eᵢᵢ`. -/
theorem mapₙₐ_comp_singleNonUnitalStarAlgHom {B : Type*} [NonUnitalSemiring B] [StarRing B]
    [Module ℂ B] (φ : A →⋆ₙₐ[ℂ] B) (i : n) :
    (mapₙₐ φ).comp (singleNonUnitalStarAlgHom A i) = (singleNonUnitalStarAlgHom B i).comp φ := by
  ext a j k
  simp [Matrix.single_apply, map_apply, apply_ite φ]

end CStarMatrix
