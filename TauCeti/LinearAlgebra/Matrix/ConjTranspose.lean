/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Algebra.Star.StarRingHom
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Star.Basic
import TauCeti.Data.Matrix.Mul

/-!
# Conjugating the entries of a matrix

An entrywise star homomorphism and square submatrices commute with the star of square matrices, and
the star of a square block matrix is computed block by block.

Over a commutative star ring, conjugating the entries of a matrix is mapping it through the ring
homomorphism `starRingEnd`, so lemmas about ring homomorphisms apply to it. The entries of an
integral matrix are fixed by conjugation, so over any star ring its conjugate transpose is its
transpose. Over any star semiring, a matrix `x` pulling the sesquilinear form of Gram matrix `A`
back to that of `B` (`star x * A * x = B`) carries pairings for `B` to pairings for `A`. Over a
commutative star ring, if such an `x` pulls `J` back to an invertible hermitian matrix, then `J`
is hermitian. For a diagonal form, an entry of the pairing `Aᴴ * diagonal d * B` is the weighted
sum of the products of the entries of `A` and `B`, and reindexing the rows of `A` and `B` along `e`
replaces the weights `d` by `d ∘ e`.

Over a star algebra, the entrywise adjoint of a matrix sandwiched between two scalar matrices is the
sandwich of its entrywise adjoint between the conjugate scalar matrices. Rescaling a matrix `F` over
a commutative star semiring keeps `F * F.map star` scalar.

## Main results

* `Matrix.conjTranspose_mul_eq_of_eq_mul`: if `Qᴴ * Q = 1` and `T = Q * R`, then `Qᴴ * T = R`.
* `Matrix.sum_star_mul_apply_eq_of_eq_mul`: the entrywise version of this identity.
* `Matrix.star_map`: `(star M).map f = star (M.map f)` for an entrywise star homomorphism `f`.
* `Matrix.star_fromBlocks`: `star (fromBlocks A B C D) = fromBlocks (star A) Cᴴ Bᴴ (star D)`.
* `Matrix.fromBlocks_mul_fromBlocks_mul_conjTranspose_fromBlocks`: congruence by a block-diagonal
  matrix is blockwise congruence, `diag(A, B) diag(M, N) diag(A, B)ᴴ = diag(A M Aᴴ, B N Bᴴ)`.
* `Matrix.star_submatrix`: `star (M.submatrix e e) = (star M).submatrix e e`.
* `Matrix.map_star_eq_map_starRingEnd`: `M.map star = M.map (starRingEnd α)`.
* `Matrix.conjTranspose_map_mul_mul`: a star-preserving ring map preserves matrix pairings.
* `Matrix.transpose_map_starRingEnd`: `(M.map (starRingEnd α))ᵀ = Mᴴ`.
* `Matrix.star_map_algebraMap_mul_mul_map_algebraMap_apply`: the adjoint of an entry of
  `P * u * Q` over a star algebra, for `P` and `Q` with entries in the scalars, is the entry of
  `u.map star` sandwiched between the conjugates of `P` and `Q`.
* `Matrix.smul_mul_map_star_mem_range_scalar`: rescaling keeps `F * F.map star` scalar.
* `Matrix.conjTranspose_map_intCast`: an integral matrix, viewed as a matrix over a star ring
  such as `ℂ`, has `Xᴴ = Xᵀ`.
* `Matrix.isHermitian_diagonal_intCast`: a diagonal matrix with integer entries is hermitian.
* `Matrix.conjTranspose_zero_of_starMul` and `Matrix.conjTranspose_smul_one_of_starMul`:
  conjugate transpose fixes zero and conjugates scalar matrices using
  `TauCeti.star_zero_of_starMul`.
* `Matrix.transpose_map_mul`, `Matrix.transpose_map_transpose_map`: for an entrywise map `σ`,
  `M ↦ (M.map σ)ᵀ` reverses products when `σ` is a non-unital ring homomorphism into a commutative
  non-unital semiring, and is an involution when `σ` is.
* `Matrix.commute_transpose_iff`: over a commutative multiplication, two square matrices commute
  exactly when their transposes do.
* `Matrix.map_det_eq_det_of_transpose_map_eq`: over a commutative ring, a `σ`-hermitian matrix has
  a `σ`-fixed determinant, for a ring endomorphism `σ`.
* `Matrix.conjTranspose_mul_diagonal_mul_apply`:
  `(Aᴴ * diagonal d * B) i j = ∑ k, star (A k i) * d k * B k j`.
* `Matrix.conjTranspose_reindex_mul_diagonal_mul_reindex`: reindexing the rows of `A` and `B`
  along `e` carries the pairing through `diagonal d` to the pairing through `diagonal (d ∘ e)`.
* `Matrix.conjTranspose_submatrix_id_mul_mul_submatrix_id`: selecting columns along `e : q → p`
  commutes with quadratic form conjugation:
  `(F.submatrix id e)ᴴ * G * F.submatrix id e = (Fᴴ * G * F).submatrix e e`.
* `Matrix.conjTranspose_submatrix_id_mul_mul`: selecting columns of the left factor along
  `e : l → n` selects the corresponding rows of `Aᴴ * G * W`:
  `(A.submatrix id e)ᴴ * G * W = (Aᴴ * G * W).submatrix e id`.
* `Matrix.submatrix_conjTranspose_mul_self_sub_one`: selecting columns along an embedding
  commutes with the Gram defect `Fᴴ * F - 1`.
* `Matrix.conjTranspose_submatrix_mul_submatrix_eq_of_iff`: the Gram matrix of a set of rows
  depends only on the set, not on its defining predicate.
* `Matrix.conjTranspose_mul_mul_mul_eq_of_commute`: if `Y` commutes with `J`, then
  `Yᴴ B Y J = Yᴴ (B J) Y`.
* `Matrix.conjugate_mul_mul_eq_conjTranspose_mul`: conjugating
  `T₂ * Q * (A * T₁)` by a square root `L` of `A` commuting with `T₁` and `T₂` gives the Gram
  product `(R * L * T₂)ᴴ * (R * L * T₁)`, where `Rᴴ * R = Q`.
* `Matrix.conjTranspose_mul_mul_mul_of_star_mul_mul_eq`: if `star x * A * x = B`, then
  `(x F)ᴴ A (x F') = Fᴴ B F'`.
* `Matrix.mul_add_zsmul_conjTranspose_mul_conjTranspose`: the pullback `ψ ↦ A ψ Aᴴ` commutes with
  `ψ ↦ ψ + z ψᴴ`.
* `Matrix.mul_mul_mul_conjTranspose_mul_conjTranspose_of_mul_eq_one`: if `B A = 1`, the congruence
  by `B` undoes the congruence by `A`.
* `Matrix.conjTranspose_inv_mul_mul_mul_inv_mul`: for invertible `x` with `star x * A * x = B`,
  `(x⁻¹ F)ᴴ B (x⁻¹ G) = Fᴴ A G`.
* `Matrix.conjTranspose_inv_mul_mul`: for invertible `x` with `star x * A * x = B`,
  `(x⁻¹ F)ᴴ B = Fᴴ A x`.
* `Matrix.IsHermitian.conjTranspose_inv_mul_mul_mul`: for hermitian invertible `A`,
  `(A⁻¹ F)ᴴ A G = Fᴴ G`.
* `Matrix.mul_nonsing_inv_sub_conjTranspose`: the difference of a quotient and its conjugate
  transpose, `P Q⁻¹ - (P Q⁻¹)ᴴ = Q⁻ᴴ (Qᴴ P - Pᴴ Q) Q⁻¹`.
* `Matrix.eq_smul_conjTranspose_inv_mul_inv`: for invertible `x` with `star x * A * x = c • 1`,
  `A = c • (x⁻¹)ᴴ x⁻¹`.
* `Matrix.transposeStarRingEquiv`: transpose as a star ring equivalence to the opposite.
* `Matrix.isStarOrtho_transpose_transpose_iff`: transposing two matrices preserves and reflects
  star orthogonality over commutative coefficients.
* `Matrix.conjTranspose_mul_inv_mul_mul_mul_inv`: for invertible `b` with
  `bᴴ * B * b = Mᴴ * A * M`, `(M * b⁻¹)ᴴ * A * (M * b⁻¹) = B`.
* `Matrix.IsHermitian.conjTranspose_mul_mul`,
  `Matrix.IsHermitian.conjTranspose_mul_mul_eq_one_of_eq_one`, and
  `Matrix.IsHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero`: conjugate transpose swaps the outer
  factors of a hermitian pairing `Xᴴ * A * Y`.
* `Matrix.IsHermitian.conjTranspose_mul_mul_eq_zero_comm` and
  `Matrix.conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero`: for hermitian `A`,
  `Xᴴ * (A * Y) = 0` is symmetric in `X` and `Y`, and gives `Xᴴ * (A * (Y * Z)) = 0`.
* `Matrix.conjTranspose_mul_mul_mul_conjTranspose_eq_one`: if `J J' = 1` and `L k = 1`, then `kᴴ J`
  is a left inverse of `J' Lᴴ`.
* `Matrix.IsHermitian.diagonal_diag`: over a star additive monoid, the diagonal part
  `diagonal A.diag` of a hermitian matrix `A` is hermitian.
* `Matrix.IsHermitian.conjTranspose_mul_mul_eq_smul_conjTranspose`: if `G₂` is Hermitian,
  `G₂ * C = Tᴴ * G₁`, and `T * C = c • 1`, then `Cᴴ * G₂ * C = c • G₁ᴴ`.
* `TauCeti.isHermitian_of_star_mul_map_mul_eq`: if `star X * J.map f * X = D` for an invertible
  hermitian `D` and a ring homomorphism `f` commuting with `star`, then `J` is hermitian.
-/

public section

namespace Matrix

section

variable {α ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι}
variable [Semiring α] [Star α] {ρ κ : Type*} [Fintype ρ]
variable {T : Matrix ρ κ α} {Q : Matrix ρ ι α} {R : Matrix ι κ α}

/-- Recover the right factor of a product `T = Q * R` when `Qᴴ * Q = 1` by multiplying by `Qᴴ`. -/
theorem conjTranspose_mul_eq_of_eq_mul (hQ : Qᴴ * Q = 1)
    (hQR : T = Q * R) : Qᴴ * T = R := by
  rw [hQR, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- Compute the right factor entrywise by summing products of entries of `Qᴴ` and `T`. -/
theorem sum_star_mul_apply_eq_of_eq_mul (hQ : Qᴴ * Q = 1)
    (hQR : T = Q * R) (j : κ) :
    ∑ i, star (Q i n) * T i j = R n j := by
  simpa only [Matrix.mul_apply, conjTranspose_apply] using
    congr_fun₂ (conjTranspose_mul_eq_of_eq_mul hQ hQR) n j

end

/-- Conjugate transpose fixes the zero matrix under a multiplicative involution. -/
@[simp]
theorem conjTranspose_zero_of_starMul {R m n : Type*} [MulZeroClass R] [StarMul R] :
    (0 : Matrix m n R)ᴴ = 0 := by
  ext i j
  simp only [conjTranspose_apply, Matrix.zero_apply, TauCeti.star_zero_of_starMul]

/-- Under a multiplicative involution, the conjugate transpose of a scalar matrix conjugates
the scalar, without requiring the involution to preserve addition. -/
@[simp high] -- Before `conjTranspose_smul_non_comm` introduces the opposite scalar action.
theorem conjTranspose_smul_one_of_starMul {R n : Type*} [MulZeroOneClass R] [StarMul R]
    [DecidableEq n] (c : R) :
    (c • (1 : Matrix n n R))ᴴ = star c • (1 : Matrix n n R) := by
  ext i j
  by_cases h : i = j <;> simp [conjTranspose_apply, h, eq_comm, TauCeti.star_zero_of_starMul]

/-- **An entrywise star homomorphism commutes with the star of square matrices**: the `star` form
of `Matrix.conjTranspose_map`. -/
theorem star_map {n α β F : Type*} [Star α] [Star β] [FunLike F α β] [StarHomClass F α β] (f : F)
    (M : Matrix n n α) : (star M).map f = star (M.map f) :=
  conjTranspose_map f (map_star f)

/-- **The star of a square block matrix**: the `star` form of `Matrix.fromBlocks_conjTranspose`.
The off-diagonal blocks may be rectangular, so they are conjugate transposed. -/
theorem star_fromBlocks {n m α : Type*} [Star α] (A : Matrix n n α) (B : Matrix n m α)
    (C : Matrix m n α) (D : Matrix m m α) :
    star (fromBlocks A B C D) = fromBlocks (star A) Cᴴ Bᴴ (star D) :=
  fromBlocks_conjTranspose A B C D

/-- **Congruence by a block-diagonal matrix is blockwise congruence**:
`diag(A, B) * diag(M, N) * diag(A, B)ᴴ = diag(A * M * Aᴴ, B * N * Bᴴ)`, for rectangular blocks `A`
and `B`. -/
theorem fromBlocks_mul_fromBlocks_mul_conjTranspose_fromBlocks {m n m' n' R : Type*} [Fintype n]
    [Fintype n'] [NonUnitalNonAssocSemiring R] [StarAddMonoid R] (A : Matrix m n R)
    (B : Matrix m' n' R) (M : Matrix n n R) (N : Matrix n' n' R) :
    fromBlocks A 0 0 B * fromBlocks M 0 0 N * (fromBlocks A 0 0 B)ᴴ =
      fromBlocks (A * M * Aᴴ) 0 0 (B * N * Bᴴ) := by
  simp [fromBlocks_conjTranspose, fromBlocks_multiply]

/-- **A square submatrix of the star is the star of the submatrix**: the `star` form of
`Matrix.conjTranspose_submatrix` for square submatrices of a square matrix. -/
@[simp]
theorem star_submatrix {l m α : Type*} [Star α] (M : Matrix m m α) (e : l → m) :
    star (M.submatrix e e) = (star M).submatrix e e :=
  conjTranspose_submatrix M e e

/-- Matrix transpose is a star ring equivalence to the opposite over commutative coefficients. -/
def transposeStarRingEquiv (n R : Type*) [Fintype n] [AddCommMonoid R] [CommMagma R] [Star R] :
    Matrix n n R ≃⋆+* (Matrix n n R)ᵐᵒᵖ where
  __ := transposeRingEquiv n R
  map_star' x := by
    -- The inherited function takes the multiplicative opposite of the transpose.
    change MulOpposite.op (star x)ᵀ = star (MulOpposite.op xᵀ)
    simp only [← MulOpposite.op_star, star_eq_conjTranspose,
      conjTranspose_transpose_eq_transpose_conjTranspose]

/-- The star ring equivalence acts by taking the opposite of the transpose. -/
@[simp]
theorem transposeStarRingEquiv_apply {n R : Type*} [Fintype n] [AddCommMonoid R] [CommMagma R]
    [Star R] (p : Matrix n n R) : transposeStarRingEquiv n R p = MulOpposite.op pᵀ :=
  -- The underlying function is inherited from `Matrix.transposeRingEquiv`.
  (rfl)

/-- The inverse star ring equivalence transposes the underlying matrix. -/
@[simp]
theorem transposeStarRingEquiv_symm_apply {n R : Type*} [Fintype n] [AddCommMonoid R] [CommMagma R]
    [Star R] (p : (Matrix n n R)ᵐᵒᵖ) : (transposeStarRingEquiv n R).symm p = p.unopᵀ :=
  -- The inverse function is inherited from `Matrix.transposeRingEquiv`.
  (rfl)

/-- Transposing both matrices over commutative coefficients preserves and reflects
star orthogonality. -/
@[simp]
theorem isStarOrtho_transpose_transpose_iff {n R : Type*} [Fintype n]
    [NonUnitalCommSemiring R] [StarRing R] (p q : Matrix n n R) :
    IsStarOrtho pᵀ qᵀ ↔ IsStarOrtho p q := by
  simpa only [transposeStarRingEquiv_apply, IsStarOrtho.op_iff] using
    IsStarOrtho.map_iff (f := transposeStarRingEquiv n R) (EquivLike.injective _) (p := p) (q := q)

variable {l m α : Type*} [CommSemiring α] [StarRing α]

/-- Conjugating the entries of a matrix is mapping it through the ring homomorphism
`starRingEnd α`, so that lemmas about ring homomorphisms, such as `Matrix.map_mul` and
`RingHom.map_det`, apply to it. -/
theorem map_star_eq_map_starRingEnd (M : Matrix l m α) : M.map star = M.map (starRingEnd α) := by
  ext
  exact (starRingEnd_apply _).symm

/-- The transpose of the entrywise conjugate of a matrix, written with the ring homomorphism
`starRingEnd α`, is its conjugate transpose. -/
@[simp]
theorem transpose_map_starRingEnd (M : Matrix l m α) : (M.map (starRingEnd α))ᵀ = Mᴴ := by
  ext
  simp [starRingEnd_apply]

/-- The linear-first Gram equation is the conjugate-first equation for the transposed forms,
with the **same** representing matrix. -/
theorem transpose_mul_mul_map_star_eq_iff {R n : Type*} [Fintype m] [NonUnitalCommSemiring R]
    [Star R] (X : Matrix m n R) (G : Matrix m m R) (B : Matrix n n R) :
    Xᵀ * G * X.map star = B ↔ Xᴴ * Gᵀ * X = Bᵀ := by
  rw [← transpose_inj (B := B), ← conjTranspose_transpose]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Conjugating the representing matrix and transposing both Gram matrices preserves
and reflects the conjugate-first representation equation. -/
@[simp]
theorem conjTranspose_map_star_mul_transpose_mul_map_star_eq_iff {R n : Type*} [Fintype m]
    [NonUnitalCommSemiring R] [InvolutiveStar R] (X : Matrix m n R) (G : Matrix m m R)
    (B : Matrix n n R) : (X.map star)ᴴ * Gᵀ * X.map star = Bᵀ ↔ Xᴴ * G * X = B := by
  have h : (X.map star)ᴴ = Xᵀ := by ext; simp
  rw [h, transpose_mul_mul_map_star_eq_iff, transpose_transpose, transpose_transpose]

/-- The adjoint of an entry of a matrix `u` over a star `R`-algebra sandwiched between two matrices
with entries in `R` is the entry of `u.map star` sandwiched between the entrywise conjugates of the
scalar matrices. -/
theorem star_map_algebraMap_mul_mul_map_algebraMap_apply {R A l m n o : Type*} [CommSemiring R]
    [StarRing R] [Semiring A] [StarRing A] [Algebra R A] [StarModule R A] [Fintype m] [Fintype n]
    (P : Matrix l m R) (u : Matrix m n A) (Q : Matrix n o R) (i : l) (j : o) :
    star ((P.map (algebraMap R A) * u * Q.map (algebraMap R A)) i j) =
      ((P.map star).map (algebraMap R A) * u.map star * (Q.map star).map (algebraMap R A)) i j := by
  simp only [map_algebraMap_mul_mul_map_algebraMap_apply, star_sum, star_smul, star_mul',
    map_apply]

/-- Rescaling keeps `F * F.map star` scalar: `(c • F) * (c • F).map star` is
`(c * star c) • (F * F.map star)`. -/
theorem smul_mul_map_star_mem_range_scalar {R n : Type*} [CommSemiring R] [StarRing R] [Fintype n]
    [DecidableEq n] {F : Matrix n n R} (hF : F * F.map star ∈ Set.range (scalar n)) (c : R) :
    (c • F) * (c • F).map star ∈ Set.range (scalar n) := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨c * star c * d, ?_⟩
  rw [map_smul' star c F star_mul', smul_mul_smul_comm, ← hd]
  ext i j
  simp [scalar_apply, diagonal_apply, mul_assoc]

/-- An integral matrix, viewed as a matrix over a star ring, has `Xᴴ = Xᵀ`. -/
@[simp]
theorem conjTranspose_map_intCast {R : Type*} [Ring R] [StarRing R] (X : Matrix l m ℤ) :
    (X.map ((↑) : ℤ → R))ᴴ = (X.map ((↑) : ℤ → R))ᵀ := by
  ext i j
  simp

/-- A ring homomorphism commuting with star preserves matrix pairings, applying it to the
form and both families of vectors. -/
theorem conjTranspose_map_mul_mul {n q r R S : Type*} [Fintype n] [NonAssocSemiring R]
    [StarRing R] [NonAssocSemiring S] [StarRing S] {f : R →+* S}
    (hf : ∀ a, f (star a) = star (f a)) (A : Matrix n n R)
    (F : Matrix n q R) (G : Matrix n r R) :
    (F.map f)ᴴ * A.map f * G.map f = (Fᴴ * A * G).map f := by
  rw [← conjTranspose_map f hf, ← Matrix.map_mul, ← Matrix.map_mul]

/-- The `σ`-twisted transpose reverses products: `((M N) ^ σ)ᵀ = (N ^ σ)ᵀ (M ^ σ)ᵀ`, where `^ σ`
applies `σ` to every entry, for `σ : R → T` in any type of non-unital ring homomorphisms into a
commutative non-unital semiring `T`. -/
theorem transpose_map_mul {m n R T S : Type*} [Fintype m] [NonUnitalNonAssocSemiring R]
    [NonUnitalNonAssocCommSemiring T] [FunLike S R T] [NonUnitalRingHomClass S R T] (σ : S)
    (M : Matrix l m R) (N : Matrix m n R) : ((M * N).map σ)ᵀ = (N.map σ)ᵀ * (M.map σ)ᵀ := by
  rw [Matrix.map_mul, Matrix.transpose_mul]

/-- For an involution `σ`, the `σ`-twisted transpose is an involution on matrices. -/
@[simp]
theorem transpose_map_transpose_map {n R : Type*} {σ : R → R} (hσ : Function.Involutive σ)
    (M : Matrix l n R) : (((M.map σ)ᵀ).map σ)ᵀ = M := by
  rw [transpose_map, transpose_transpose]
  exact map_involutive hσ M

/-- Over a commutative multiplication, two square matrices commute exactly when their transposes
do, since transposition reverses products. -/
@[simp]
theorem commute_transpose_iff {n R : Type*} [Fintype n] [AddCommMonoid R] [CommMagma R]
    {A B : Matrix n n R} : Commute Aᵀ Bᵀ ↔ Commute A B := by
  rw [commute_iff_eq, commute_iff_eq, ← transpose_mul, ← transpose_mul, transpose_inj, eq_comm]

/-- Over a commutative ring, a square matrix that is `σ`-hermitian, `(M ^ σ)ᵀ = M`, for a ring
endomorphism `σ`, has a `σ`-fixed determinant. -/
theorem map_det_eq_det_of_transpose_map_eq {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [FunLike S R R] [RingHomClass S R R] {σ : S} {M : Matrix n n R}
    (hM : (M.map σ)ᵀ = M) : σ M.det = M.det :=
  calc σ M.det
    _ = (M.map σ).det := by simpa using RingHom.map_det (σ : R →+* R) M
    _ = M.det := by rw [← det_transpose, hM]

section DiagonalForm

variable {k n p q R : Type*} [Fintype k] [DecidableEq k] [NonUnitalNonAssocSemiring R] [Star R]

/-- An entry of the pairing `Aᴴ * diagonal d * B` through a diagonal form is the weighted sum
`∑ k, star (A k i) * d k * B k j`. -/
theorem conjTranspose_mul_diagonal_mul_apply (A : Matrix k p R) (d : k → R) (B : Matrix k q R)
    (i : p) (j : q) : (Aᴴ * diagonal d * B) i j = ∑ l, star (A l i) * d l * B l j := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply]

/-- Reindexing the rows of `A` and `B` along `e : k ≃ n`, and their columns along `f` and `g`,
carries the pairing through `diagonal d` to the reindexed pairing through `diagonal (d ∘ e)`. -/
theorem conjTranspose_reindex_mul_diagonal_mul_reindex {p' q' : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix k p R) (B : Matrix k q R) (d : n → R) (e : k ≃ n) (f : p ≃ p')
    (g : q ≃ q') :
    (reindex e f A)ᴴ * diagonal d * reindex e g B = reindex f g (Aᴴ * diagonal (d ∘ e) * B) := by
  have hd : diagonal d = (diagonal (d ∘ e)).submatrix e.symm e.symm := by
    rw [submatrix_diagonal_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  rw [hd]
  simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]

end DiagonalForm

/-- Selecting columns along `e : q → p` commutes with quadratic form conjugation:
`(F.submatrix id e)ᴴ * G * F.submatrix id e = (Fᴴ * G * F).submatrix e e`. -/
theorem conjTranspose_submatrix_id_mul_mul_submatrix_id {n p q R : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring R] [Star R] (F : Matrix n p R) (G : Matrix n n R) (e : q → p) :
    (F.submatrix id e)ᴴ * G * F.submatrix id e = (Fᴴ * G * F).submatrix e e := by
  rw [← submatrix_mul_equiv _ _ _ (Equiv.refl _), ← submatrix_mul_equiv _ _ _ (Equiv.refl _)]
  simp [conjTranspose_submatrix]

/-- Selecting columns of `A` along `e : l → n` before forming `Aᴴ * G * W` selects the
corresponding rows of `Aᴴ * G * W`:
`(A.submatrix id e)ᴴ * G * W = (Aᴴ * G * W).submatrix e id`. -/
theorem conjTranspose_submatrix_id_mul_mul {l m n p q R : Type*} [Fintype m] [Fintype p]
    [AddCommMonoid R] [Mul R] [Star R] (A : Matrix m n R) (G : Matrix m p R) (W : Matrix p q R)
    (e : l → n) :
    (A.submatrix id e)ᴴ * G * W = (Aᴴ * G * W).submatrix e id := by
  rw [← submatrix_mul_equiv _ _ _ (Equiv.refl _), ← submatrix_mul_equiv _ _ _ (Equiv.refl _)]
  simp [conjTranspose_submatrix]

/-- Selecting columns along an embedding `e : q ↪ p` commutes with the Gram defect from the
identity: `(Fᴴ * F - 1).submatrix e e = (F.submatrix id e)ᴴ * F.submatrix id e - 1`. -/
theorem submatrix_conjTranspose_mul_self_sub_one {n p q R : Type*} [Fintype n] [DecidableEq p]
    [DecidableEq q] [NonAssocSemiring R] [Sub R] [Star R] (F : Matrix n p R) (e : q ↪ p) :
    (Fᴴ * F - 1).submatrix e e = (F.submatrix id e)ᴴ * F.submatrix id e - 1 := by
  classical
  have h := conjTranspose_submatrix_id_mul_mul_submatrix_id F 1 e
  rw [Matrix.mul_one, Matrix.mul_one] at h
  simp only [submatrix_sub, Pi.sub_apply]
  rw [submatrix_one_embedding, h]

/-- The Gram matrix of a set of rows depends only on the set, not on its defining predicate. -/
theorem conjTranspose_submatrix_mul_submatrix_eq_of_iff {α n p : Type*}
    [NonUnitalNonAssocSemiring α] [Star α] {q r : n → Prop} [Fintype {i // q i}]
    [Fintype {i // r i}] (Z : Matrix n p α) (h : ∀ i, q i ↔ r i) :
    (Z.submatrix (Subtype.val : {i // q i} → n) id)ᴴ * Z.submatrix Subtype.val id =
      (Z.submatrix (Subtype.val : {i // r i} → n) id)ᴴ * Z.submatrix Subtype.val id := by
  let e : {i // q i} ≃ {i // r i} := Equiv.subtypeEquivRight h
  -- Since `Subtype.val ∘ e = Subtype.val`, the rows indexed by `q` are those indexed by `r`
  -- reindexed along `e`, by definition of `submatrix`.
  calc _ = (Z.submatrix (Subtype.val : {i // r i} → n) id)ᴴ.submatrix id e *
        (Z.submatrix (Subtype.val : {i // r i} → n) id).submatrix e id := rfl
    _ = _ := by rw [submatrix_mul_equiv, submatrix_id_id]

/-- If `Y` commutes with `J`, then `Yᴴ B Y J = Yᴴ (B J) Y`. In particular a similitude `Y` of `B`
that commutes with `J` is a similitude of `B J` with the same multiplier. -/
theorem conjTranspose_mul_mul_mul_eq_of_commute {n α : Type*} [Fintype n] [Semiring α]
    [StarRing α] {Y J : Matrix n n α} (h : Commute Y J) (B : Matrix n n α) :
    Yᴴ * B * Y * J = Yᴴ * (B * J) * Y := by
  simp only [Matrix.mul_assoc, h.eq]

/-- For a square root `L * L = A` and a factorisation `Rᴴ * R = Q`, where `R` may be rectangular,
with `L` invertible, `L` and `T₂` Hermitian and `L` commuting with `T₁` and `T₂`, conjugating
`T₂ * Q * (A * T₁)` by `L` gives the Gram product `Xᴴ₂ * X₁` with `Xᵢ = R * L * Tᵢ`. -/
theorem conjugate_mul_mul_eq_conjTranspose_mul {m n α : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [CommRing α] [StarRing α] {A Q T₁ T₂ L : Matrix n n α} {R : Matrix m n α}
    (hLL : L * L = A) (hL : IsUnit L.det) (hRR : Rᴴ * R = Q) (hLh : Lᴴ = L) (hT₂ : T₂ᴴ = T₂)
    (hLT₁ : Commute L T₁) (hLT₂ : Commute L T₂) :
    L * (T₂ * Q * (A * T₁)) * L⁻¹ = (R * L * T₂)ᴴ * (R * L * T₁) := by
  have h₁ : L * T₁ * L⁻¹ = T₁ := by
    rw [hLT₁.eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hL, Matrix.mul_one]
  -- Expand the Gram product and cancel the final square root against its inverse.
  rw [conjTranspose_mul, conjTranspose_mul, hT₂, hLh, ← hLL, ← hRR]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L T₁, h₁, ← Matrix.mul_assoc L T₂, hLT₂.eq]
  simp only [Matrix.mul_assoc]

section NonUnitalSemiring

variable {n R : Type*} [Fintype n] [NonUnitalSemiring R] [StarRing R] {A : Matrix n n R}

/-- If `x` pulls the form of Gram matrix `A` back to the form of Gram matrix `B`, that is
`star x * A * x = B`, then the pairing for `A` of the families of vectors `x * F` and `x * F'` is
the pairing for `B` of the families `F` and `F'`: `(x F)ᴴ A (x F') = Fᴴ B F'`. Here `x` sends
vectors on the side of `B` to vectors on the side of `A`. For `F' = F` this compares Gram matrices,
and for `B = A` an isometry of `A` does not change them. -/
theorem conjTranspose_mul_mul_mul_of_star_mul_mul_eq {m' : Type*} {B x : Matrix n n R}
    (hx : star x * A * x = B) (F : Matrix n m R) (F' : Matrix n m' R) :
    (x * F)ᴴ * A * (x * F') = Fᴴ * B * F' := by
  rw [← hx]
  simp only [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]

end NonUnitalSemiring

section NonUnitalRing

variable {m n R : Type*} [Fintype n] [NonUnitalRing R] [StarRing R]

/-- The pullback `ψ ↦ A ψ Aᴴ` along a matrix `A` commutes with `ψ ↦ ψ + z ψᴴ`:
`A (ψ + z ψᴴ) Aᴴ = A ψ Aᴴ + z (A ψ Aᴴ)ᴴ`. -/
theorem mul_add_zsmul_conjTranspose_mul_conjTranspose (ψ : Matrix n n R) (z : ℤ)
    (A : Matrix m n R) : A * (ψ + z • ψᴴ) * Aᴴ = A * ψ * Aᴴ + z • (A * ψ * Aᴴ)ᴴ := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end NonUnitalRing

section Semiring

variable {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [StarRing R]

/-- **Cancelling a congruence**: if `B A = 1`, then `B (A χ Aᴴ) Bᴴ = χ`. The matrices may be
rectangular, as for a split injection `A` with a left inverse `B`; for an invertible `A` and
`B = A⁻¹`, the congruence by `A⁻¹` undoes the congruence by `A`. -/
theorem mul_mul_mul_conjTranspose_mul_conjTranspose_of_mul_eq_one {m : Type*} [Fintype m]
    {A : Matrix m n R} {B : Matrix n m R} (h : B * A = 1) (χ : Matrix n n R) :
    B * (A * χ * Aᴴ) * Bᴴ = χ := by
  simp only [Matrix.mul_assoc]
  rw [← conjTranspose_mul, h, conjTranspose_one, Matrix.mul_one, ← Matrix.mul_assoc, h,
    Matrix.one_mul]

end Semiring

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] {A : Matrix n n R}

/-- Pulling both families of vectors back by an invertible frame changes their pairing
from the pulled-back form `B` to the original form `A`. -/
theorem conjTranspose_inv_mul_mul_mul_inv_mul {q r : Type*} {B : Matrix n n R} {x : GL n R}
    (hx : star (x : Matrix n n R) * A * x = B) (F : Matrix n q R) (G : Matrix n r R) :
    ((x : Matrix n n R)⁻¹ * F)ᴴ * B * ((x : Matrix n n R)⁻¹ * G) = Fᴴ * A * G := by
  rw [← conjTranspose_mul_mul_mul_of_star_mul_mul_eq hx]
  simp only [mul_nonsing_inv_cancel_left _ _ (isUnits_det_units x)]

/-- Pulling a family of vectors back by an invertible frame `x` with `star x * A * x = B` turns its
pairing with the pulled-back form `B` into its pairing with the original form `A`, followed by `x`:
`(x⁻¹ F)ᴴ B = Fᴴ A x`. -/
theorem conjTranspose_inv_mul_mul {q : Type*} {B : Matrix n n R} {x : GL n R}
    (hx : star (x : Matrix n n R) * A * x = B) (F : Matrix n q R) :
    ((x : Matrix n n R)⁻¹ * F)ᴴ * B = Fᴴ * A * (x : Matrix n n R) := by
  rw [← conjTranspose_inv_mul_mul_mul_inv_mul hx F (x : Matrix n n R),
    nonsing_inv_mul _ (isUnits_det_units x), Matrix.mul_one]

/-- For a hermitian invertible `A`, pairing `A⁻¹ F` with `G` through `A` is the plain pairing of `F`
with `G`: `(A⁻¹ F)ᴴ A G = Fᴴ G`. -/
theorem IsHermitian.conjTranspose_inv_mul_mul_mul {q r : Type*} (hA : A.IsHermitian)
    (huA : IsUnit A) (F : Matrix n q R) (G : Matrix n r R) : (A⁻¹ * F)ᴴ * A * G = Fᴴ * G := by
  simp only [conjTranspose_mul, hA.inv.eq, Matrix.mul_assoc,
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det A).1 huA)]

/-- If an invertible frame `x` turns `A` into a scalar matrix, `star x * A * x = c • 1`, then
`A = c • (x⁻¹)ᴴ x⁻¹`. -/
theorem eq_smul_conjTranspose_inv_mul_inv {x : GL n R} {c : R}
    (hx : star (x : Matrix n n R) * A * x = c • 1) :
    A = c • (((x : Matrix n n R)⁻¹)ᴴ * (x : Matrix n n R)⁻¹) := by
  simpa [Matrix.mul_smul, Matrix.smul_mul] using
    (conjTranspose_inv_mul_mul_mul_inv_mul hx (1 : Matrix n n R) (1 : Matrix n n R)).symm

/-- For square matrices `P` and `Q`, `P Q⁻¹ - (P Q⁻¹)ᴴ = Q⁻ᴴ (Qᴴ P - Pᴴ Q) Q⁻¹`. If `Q` is not
invertible, both sides are `0`. -/
theorem mul_nonsing_inv_sub_conjTranspose (P Q : Matrix n n R) :
    P * Q⁻¹ - (P * Q⁻¹)ᴴ = Q⁻¹ᴴ * (Qᴴ * P - Pᴴ * Q) * Q⁻¹ := by
  by_cases hQ : IsUnit Q.det
  · have hQh : IsUnit Qᴴ.det := by rwa [det_conjTranspose, isUnit_star]
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc _ Pᴴ,
      mul_nonsing_inv_cancel_right _ _ hQ, conjTranspose_mul, conjTranspose_nonsing_inv,
      nonsing_inv_mul_cancel_left _ _ hQh]
  · simp [nonsing_inv_apply_not_isUnit _ hQ]

/-- In dimension two the alternating form intertwines entrywise conjugation with
the conjugate transpose of the adjugate. -/
theorem fin_two_mul_map_star_eq_star_adjugate_mul (B : Matrix (Fin 2) (Fin 2) R) :
    !![0, 1; -1, 0] * B.map star = star B.adjugate * !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]

end CommRing

/-- If `b` is invertible and `bᴴ * B * b = Mᴴ * A * M`, then `(M * b⁻¹)ᴴ * A * (M * b⁻¹) = B`.
In particular, when `B = A`, `M * b⁻¹` preserves the sesquilinear form with Gram matrix `A`. -/
theorem conjTranspose_mul_inv_mul_mul_mul_inv {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [CommRing R] [StarRing R]
    {A : Matrix m m R} {B b : Matrix n n R} {M : Matrix m n R}
    (hb : IsUnit b.det) (h : bᴴ * B * b = Mᴴ * A * M) :
    (M * b⁻¹)ᴴ * A * (M * b⁻¹) = B := by
  have hx := conjTranspose_inv_mul_mul_mul_inv_mul (A := B) (B := Mᴴ * A * M)
    (x := (Matrix.isUnit_iff_isUnit_det b |>.mpr hb).unit)
    (by simp only [IsUnit.unit_spec, star_eq_conjTranspose]; exact h)
    (1 : Matrix n n R) (1 : Matrix n n R)
  simpa only [IsUnit.unit_spec, Matrix.mul_one, conjTranspose_one, Matrix.one_mul,
    conjTranspose_mul, Matrix.mul_assoc] using hx

/-- For a hermitian matrix `A`, the conjugate transpose of `Xᴴ * A * Y` is `Yᴴ * A * X`. -/
theorem IsHermitian.conjTranspose_mul_mul {n m₁ m₂ R : Type*} [Fintype n] [Semiring R]
    [StarRing R] {A : Matrix n n R} (hA : A.IsHermitian) (X : Matrix n m₁ R) (Y : Matrix n m₂ R) :
    (Xᴴ * A * Y)ᴴ = Yᴴ * A * X := by
  simp [Matrix.mul_assoc, hA.eq]

/-- For a hermitian matrix `A`, if `Xᴴ * A * Y = 1`, then `Yᴴ * A * X = 1`. -/
theorem IsHermitian.conjTranspose_mul_mul_eq_one_of_eq_one {n m R : Type*} [Fintype n]
    [DecidableEq m] [Semiring R] [StarRing R] {A : Matrix n n R} (hA : A.IsHermitian)
    {X Y : Matrix n m R} (h : Xᴴ * A * Y = 1) : Yᴴ * A * X = 1 := by
  rw [← conjTranspose_one, ← h, hA.conjTranspose_mul_mul]

/-- For a hermitian matrix `A`, if `Xᴴ * A * Y = 0`, then `Yᴴ * A * X = 0`. -/
theorem IsHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero {n m₁ m₂ R : Type*} [Fintype n]
    [Semiring R] [StarRing R] {A : Matrix n n R} (hA : A.IsHermitian) {X : Matrix n m₁ R}
    {Y : Matrix n m₂ R} (h : Xᴴ * A * Y = 0) : Yᴴ * A * X = 0 := by
  rw [← conjTranspose_zero, ← h, hA.conjTranspose_mul_mul]

/-- If `Xᴴ * (A * Y) = 0`, then `Xᴴ * (A * (Y * Z)) = 0` for every `Z`. -/
theorem conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero {n l o p R : Type*}
    [Fintype n] [Fintype l] [Semiring R] [Star R] {A : Matrix n n R} {X : Matrix n o R}
    {Y : Matrix n l R} (h : Xᴴ * (A * Y) = 0) (Z : Matrix l p R) : Xᴴ * (A * (Y * Z)) = 0 := by
  rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc, h, Matrix.zero_mul]

/-- For a hermitian matrix `A`, `Xᴴ * (A * Y) = 0` if and only if `Yᴴ * (A * X) = 0`: the
symmetric form of `Matrix.IsHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero`, with the
products associated to the right. -/
theorem IsHermitian.conjTranspose_mul_mul_eq_zero_comm {n l o R : Type*} [Fintype n] [Semiring R]
    [StarRing R] {A : Matrix n n R} (hA : A.IsHermitian) {X : Matrix n o R} {Y : Matrix n l R} :
    Xᴴ * (A * Y) = 0 ↔ Yᴴ * (A * X) = 0 := by
  simp only [← Matrix.mul_assoc]
  exact ⟨hA.conjTranspose_mul_mul_eq_zero_of_eq_zero, hA.conjTranspose_mul_mul_eq_zero_of_eq_zero⟩

/-- If `J J' = 1` and `L k = 1`, then `kᴴ J` is a left inverse of `J' Lᴴ`. -/
theorem conjTranspose_mul_mul_mul_conjTranspose_eq_one {n m R : Type*} [Fintype n]
    [DecidableEq n] [DecidableEq m] [Semiring R] [StarRing R] {J J' : Matrix n n R}
    {k : Matrix n m R} {L : Matrix m n R} (hJJ' : J * J' = 1) (hLk : L * k = 1) :
    kᴴ * J * (J' * Lᴴ) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc J, hJJ', Matrix.one_mul, ← conjTranspose_mul, hLk,
    conjTranspose_one]

/-- A diagonal matrix with integer entries is hermitian over every star ring. In particular this
holds for the sign matrix `diagonal fun i ↦ ((ε i : ℤ) : R)` of `ε : n → ℤˣ`. -/
@[simp]
theorem isHermitian_diagonal_intCast {n R : Type*} [DecidableEq n] [NonAssocRing R] [StarRing R]
    (z : n → ℤ) : (diagonal fun i ↦ (z i : R)).IsHermitian :=
  isHermitian_diagonal_iff.2 fun i ↦ isSelfAdjoint_iff.2 (star_intCast (z i))

/-- The diagonal part `diagonal A.diag` of a hermitian matrix `A` is hermitian. -/
@[simp]
theorem IsHermitian.diagonal_diag {n α : Type*} [DecidableEq n] [AddMonoid α] [StarAddMonoid α]
    {A : Matrix n n α} (hA : A.IsHermitian) : (diagonal A.diag).IsHermitian :=
  isHermitian_diagonal_iff.2 fun i ↦ by
    rw [isSelfAdjoint_iff, diag_apply]
    exact hA.apply i i

/-- **Matrix pullback identity for an adjoint with `T * C = c • 1`.**
If `G₂` is Hermitian over a commutative star semiring, `G₂ * C = Tᴴ * G₁`, and
`T * C = c • 1`, then `Cᴴ * G₂ * C = c • G₁ᴴ`. -/
theorem IsHermitian.conjTranspose_mul_mul_eq_smul_conjTranspose
    {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R] [StarRing R] [DecidableEq m]
    {G₁ : Matrix m m R} {G₂ : Matrix n n R} (hG₂ : G₂.IsHermitian)
    {T : Matrix m n R} {C : Matrix n m R} {c : R}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) :
    Cᴴ * G₂ * C = c • G₁ᴴ := by
  have hCG : Cᴴ * G₂ = G₁ᴴ * T := by
    simpa only [conjTranspose_mul, hG₂.eq, conjTranspose_conjTranspose] using congrArg (·ᴴ) hGC
  rw [hCG, Matrix.mul_assoc, hTC, Matrix.mul_smul, Matrix.mul_one]

end Matrix

namespace TauCeti

open Matrix

/-- **A matrix pulled back to an invertible hermitian matrix is hermitian.** If `X* J X = D` over
`R` for a square matrix `J` over a star field `K`, a ring homomorphism `f : K → R` to a nontrivial
commutative star ring that commutes with `star`, and an invertible hermitian `D`, then `J` is
hermitian. -/
theorem isHermitian_of_star_mul_map_mul_eq {m K R : Type*} [Fintype m] [DecidableEq m] [Field K]
    [StarRing K] [CommRing R] [StarRing R] [Nontrivial R] (f : K →+* R)
    (hf : ∀ k, f (star k) = star (f k))
    {J : Matrix m m K} {X D : Matrix m m R} (hD : D.IsHermitian) (hDu : IsUnit D)
    (h : star X * J.map f * X = D) : J.IsHermitian := by
  have hX : IsUnit X := isUnit_of_mul_isUnit_right (h ▸ hDu)
  refine (isHermitian_map_iff hf f.injective).1 (hX.isSelfAdjoint_conjugate_iff'.1 ?_)
  rw [h]
  exact hD

end TauCeti
