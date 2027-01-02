/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.Algebra.GroupWithZero.Pi

/-!
# Kronecker products: distributivity, entrywise maps, and block identities

The Kronecker product `⊗ₖₜ[R]` of matrices with entries in two different `R`-modules distributes
over addition in the left factor (`Matrix.add_kroneckerTMul'`); Mathlib states this only when both
factors have the same entry type. Entrywise application of a multiplicative map commutes with
`⊗ₖ`. Over a noncommutative semiring, the mixed-product property holds when the entries of the
two inner factors commute.

A Kronecker product `Matrix.single i j 1 ⊗ₖ X` is the block matrix carrying `X` in the block from
`j` to `i` and zero elsewhere. Such block matrices multiply along chains: the product of
`single (a t) (b t) 1 ⊗ₖ X t` over a chain in which each block starts where the next one ends is
the single block of the product of the `X t`. Over a commutative semiring, `A ⊗ₖ B` acts
factorwise on pure coordinate tensors `p ↦ a p.fst * b p.snd`, and the corresponding bilinear
pairing factors as the product of the two factor pairings. Over a commutative semiring, the
matrices `A ⊗ₖ 1` and `1 ⊗ₖ B` commute, and their product is `A ⊗ₖ B`.

## Main results

* `Matrix.add_kroneckerTMul'`: `(A₁ + A₂) ⊗ₖₜ[R] B = A₁ ⊗ₖₜ[R] B + A₂ ⊗ₖₜ[R] B`.
* `Matrix.kronecker_sum`: `A ⊗ₖ ∑ j ∈ s, B j = ∑ j ∈ s, A ⊗ₖ B j`.
* `Matrix.map_kronecker`: `(A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f` for multiplicative `f`.
* `Matrix.kronecker_pow`: `(A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k)` over a commutative semiring.
* `Matrix.kroneckerMap_smul_mul_mul`, `Matrix.kroneckerMap_smul_pow`,
  `IsNilpotent.kroneckerMap_smul`: products and powers of Kronecker products of matrices over an
  algebra with matrices of scalars are computed factorwise, so such a Kronecker product is nilpotent
  when the first factor is.
* `Matrix.mul_kronecker_mul_of_commute`: `(A * B) ⊗ₖ (C * D) = (A ⊗ₖ C) * (B ⊗ₖ D)` over a
  noncommutative semiring when the entries of `B` commute with those of `C`.
* `Matrix.mul_mul_apply_eq_sum_kronecker_transpose`: entrywise expansion of `A * X * B` as a sum
  weighted by `A ⊗ₖ Bᵀ`.
* `Matrix.dotProduct_one_kronecker_mulVec`: the pairing for `1 ⊗ₖ A` is the sum of the
  pairings for `A` on its blocks.
* `Matrix.one_kronecker_mulVec_apply`: entrywise evaluation of `(1 ⊗ₖ A) *ᵥ w`.
* `Matrix.kronecker_mulVec_mul`: `A ⊗ₖ B` acts on a product vector componentwise.
* `Matrix.forall_mulVec_mul_eq_iff_eq`: matrices which agree on all product vectors are equal.
* `Matrix.mul_kronecker_one_add_one_kronecker_mulVec_mul`: `N * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁)` acts on a
  product vector by the two terms of the Leibniz rule.
* `Matrix.forall_mulVec_mulVecLin₂_eq_iff_mul_eq_mul_kronecker`: the bilinear product with matrix
  `N` satisfies the Leibniz rule for `A`, `A₀` and `A₁` if and only if
  `A * N = N * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁)`.
* `Matrix.forall_mulVecLin₂_eq_add_iff_eq_add_mul_kronecker`: the bilinear products with matrices
  `N₀` and `N₁` differ by the homotopy with matrix `T` if and only if
  `N₁ = N₀ + (A * T + T * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁))`.
* `Matrix.mul_kronecker_one_add_one_kronecker_apply`: the entries of `N * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁)`.
* `Matrix.kronecker_mulVec_apply`: `A ⊗ₖ B` acts by `B` along the second coordinate and then
  by `A` along the first.
* `Matrix.of_curry_kronecker_one_mulVec`, `Matrix.of_curry_one_kronecker_transpose_mulVec`: on
  the entries of a matrix, `A ⊗ₖ 1` acts as left multiplication by `A`, and `1 ⊗ₖ Bᵀ` as right
  multiplication by `B`.
* `Matrix.sum_sum_kronecker`: the entry sum of `A ⊗ₖ B` is the product of the entry sums.
* `Matrix.single_one_kronecker_mul_single_one_kronecker`: two block matrices multiply blockwise.
* `Matrix.list_prod_ofFn_single_kronecker`: the product of the block matrices along a chain.
* `Matrix.conjTranspose_kronecker_mul_kronecker_mul_kronecker`: the form `B ⊗ (A⁻¹)ᵀ`, for an
  invertible hermitian `A`, on Kronecker products `X ⊗ (U A)ᵀ` and `Y ⊗ (W A)ᵀ` is
  `(Xᴴ B Y) ⊗ (W A Uᴴ)ᵀ`; `B ⊗ (A⁻¹)ᵀ` is the Gram matrix of the maps from `A` to `B`.
* `Matrix.IsHermitian.kronecker`: the Kronecker product of hermitian matrices is hermitian.
* `Matrix.mul_dotProduct_kronecker_mulVec_mul`: the dot product of `A ⊗ₖ B` on pure coordinate
  tensors `p ↦ a p.fst * b p.snd` factors.
* `Matrix.commute_kronecker_one_one_kronecker`: over a commutative semiring, `A ⊗ₖ 1` and `1 ⊗ₖ B`
  commute.
* `Matrix.kronecker_eq_kronecker_one_mul_one_kronecker`: over a semiring,
  `A ⊗ₖ B = (A ⊗ₖ 1) * (1 ⊗ₖ B)`.
* `Matrix.IsUpperTriangular.kronecker`: the Kronecker product of two upper triangular matrices
  is upper triangular for the lexicographic order.
* `Matrix.IsUpperTriangular.kronecker_one_add_one_kronecker`: the Kronecker sum of two upper
  triangular matrices is upper triangular for the lexicographic order.
* `TauCeti.pairSigns_comp_sumProdDistrib`, `TauCeti.pairSigns_comp_prodSumDistrib`: splitting the
  rows or the columns splits the product signs `(r, c) ↦ ε r * ε' c`.
* `TauCeti.diagonal_pairSigns`: the diagonal matrix of the product signs `(r, c) ↦ ε r * ε' c` is
  the Kronecker product of the diagonal matrices of `ε` and `ε'`.

## Main definitions

* `Matrix.mulVecLin₂`: the bilinear map `(a, b) ↦ N *ᵥ (a ⊗ b)` with matrix `N`.
* `TauCeti.pairSigns ε ε'`: the signs `(r, c) ↦ ε r * ε' c` on the entries of `R × C` matrices.
-/

public section

open scoped Kronecker

namespace Matrix

/-- A Kronecker product over a type without zero divisors vanishes exactly when a factor does. -/
@[simp]
theorem kronecker_eq_zero_iff {R l m n p : Type*} [MulZeroClass R] [NoZeroDivisors R]
    (A : Matrix l m R) (B : Matrix n p R) : A ⊗ₖ B = 0 ↔ A = 0 ∨ B = 0 := by
  refine ⟨fun h ↦ ?_, by rintro (h | h) <;> simp [h]⟩
  simp only [← Matrix.ext_iff, Matrix.zero_apply]
  by_contra! hne
  obtain ⟨⟨i, j, hij⟩, k, l, hkl⟩ := hne
  have he := Matrix.ext_iff.mpr h (i, k) (j, l)
  simp only [Matrix.kronecker_apply, Matrix.zero_apply] at he
  exact mul_ne_zero hij hkl he

/-- The matrix of a product equivalence is the Kronecker product of its two matrices. -/
theorem _root_.PEquiv.toMatrix_toPEquiv_kronecker_toMatrix_toPEquiv
    {K m n p q : Type*} [MulZeroOneClass K]
    [DecidableEq n] [DecidableEq q]
    (e : m ≃ n) (f : p ≃ q) :
    (e.toPEquiv.toMatrix ⊗ₖ f.toPEquiv.toMatrix : Matrix _ _ K) =
      (e.prodCongr f).toPEquiv.toMatrix := by
  rw [PEquiv.toMatrix_toPEquiv_eq, PEquiv.toMatrix_toPEquiv_eq, PEquiv.toMatrix_toPEquiv_eq,
    Matrix.kroneckerMap_submatrix_submatrix,
    Matrix.one_kronecker_one, Equiv.prodCongr_apply, Prod.map_id]

/-- Orthogonality in the first factor implies orthogonality for the tensor product form. -/
theorem kronecker_gram_eq_zero {R n i j m : Type*} [CommSemiring R] [StarMul R]
    [Fintype n] [Fintype m] {A : Matrix n n R} {U : Matrix n i R} {V : Matrix n j R}
    {a b : Type*} {B : Matrix m m R} {X : Matrix m a R} {Y : Matrix m b R} (h : Uᴴ * A * V = 0) :
    (U ⊗ₖ X)ᴴ * (A ⊗ₖ B) * (V ⊗ₖ Y) = 0 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, h, zero_kronecker]

/-- Left distributivity of `⊗ₖₜ[R]` over `+` when the two factors have different entry types.
Mathlib's `Matrix.add_kroneckerTMul` asks for both factors to have the same entry type. -/
theorem add_kroneckerTMul' {R α β l m n p : Type*} [CommSemiring R] [AddCommMonoid α]
    [AddCommMonoid β] [Module R α] [Module R β] (A₁ A₂ : Matrix l m α) (B : Matrix n p β) :
    (A₁ + A₂) ⊗ₖₜ[R] B = A₁ ⊗ₖₜ[R] B + A₂ ⊗ₖₜ[R] B :=
  kroneckerMap_add_left _ TensorProduct.add_tmul _ _ _

/-- The Kronecker product distributes over finite sums in the right factor. -/
theorem kronecker_sum {R l m n p J : Type*} [NonUnitalNonAssocSemiring R] (A : Matrix l m R)
    (s : Finset J) (B : J → Matrix n p R) : A ⊗ₖ ∑ j ∈ s, B j = ∑ j ∈ s, A ⊗ₖ B j := by
  ext
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- Entrywise application of a multiplicative map commutes with a Kronecker product. -/
@[simp]
theorem map_kronecker {R S l m n p F : Type*} [Mul R] [Mul S] [FunLike F R S]
    [MulHomClass F R S] (A : Matrix l m R) (B : Matrix n p R) (f : F) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f :=
  Matrix.ext fun ⟨i, k⟩ ⟨j, l⟩ ↦ map_mul f (A i j) (B k l)

/-- Powers of a Kronecker product of square matrices are computed factorwise. -/
theorem kronecker_pow {R m n : Type*} [CommSemiring R] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m R) (B : Matrix n n R) (k : ℕ) :
    (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => simp only [pow_zero, one_kronecker_one]
  | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, ← pow_succ, ← pow_succ]

/-- The mixed-product property for the Kronecker products of matrices over an algebra with matrices
of scalars. -/
theorem kroneckerMap_smul_mul_mul {R A l m n l' m' n' : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [Fintype m] [Fintype m'] (M : Matrix l m A) (N : Matrix m n A) (P : Matrix l' m' R)
    (Q : Matrix m' n' R) :
    kroneckerMap (fun a r ↦ r • a) (M * N) (P * Q) =
      kroneckerMap (fun a r ↦ r • a) M P * kroneckerMap (fun a r ↦ r • a) N Q := by
  let f : A →ₗ[ℕ] R →ₗ[ℕ] A := LinearMap.mk₂ ℕ (fun a r ↦ r • a) (fun a b r ↦ smul_add r a b)
    (fun c a r ↦ smul_comm r c a) (fun a r s ↦ add_smul r s a) (fun c a r ↦ smul_assoc c r a)
  simpa [f] using
    kroneckerMapBilinear_mul_mul f (fun a b r s ↦ (smul_mul_smul_comm r a s b).symm) M N P Q

/-- Powers of the Kronecker product of a square matrix over an algebra with a square matrix of
scalars are computed factorwise. -/
theorem kroneckerMap_smul_pow {R A m n : Type*} [Semiring R] [Semiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m m A) (N : Matrix n n R) (k : ℕ) :
    kroneckerMap (fun a r ↦ r • a) M N ^ k = kroneckerMap (fun a r ↦ r • a) (M ^ k) (N ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact (kroneckerMap_one_one (fun (a : A) (r : R) ↦ r • a) smul_zero (zero_smul R)
      (one_smul R 1)).symm
  | succ k ih => rw [pow_succ, ih, ← kroneckerMap_smul_mul_mul, ← pow_succ, ← pow_succ]

/-- The Kronecker product of a nilpotent matrix over an algebra with a matrix of scalars is
nilpotent. -/
theorem _root_.IsNilpotent.kroneckerMap_smul {R A m n : Type*} [Semiring R] [Semiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix m m A} (hM : IsNilpotent M) (N : Matrix n n R) :
    IsNilpotent (kroneckerMap (fun a r ↦ r • a) M N) := by
  obtain ⟨k, hk⟩ := hM
  exact ⟨k, by rw [kroneckerMap_smul_pow, hk, kroneckerMap_zero_left _ fun r ↦ smul_zero r]⟩

/-- The mixed-product property `(A * B) ⊗ₖ (C * D) = (A ⊗ₖ C) * (B ⊗ₖ D)` over a
noncommutative semiring, when every entry of `B` commutes with every entry of `C`. Mathlib's
`Matrix.mul_kronecker_mul` asks for a commutative semiring. -/
theorem mul_kronecker_mul_of_commute {R l m n l' m' n' : Type*} [NonUnitalSemiring R]
    [Fintype m] [Fintype m'] (A : Matrix l m R) (B : Matrix m n R) (C : Matrix l' m' R)
    (D : Matrix m' n' R) (h : ∀ i j k p, Commute (B i j) (C k p)) :
    (A * B) ⊗ₖ (C * D) = A ⊗ₖ C * B ⊗ₖ D := by
  ext ⟨i, k⟩ ⟨j, p⟩
  simp only [kronecker_apply, Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_assoc, ← mul_assoc (B s j), (h s j k r).eq, mul_assoc, mul_assoc]

/-- Entrywise expansion of a two-sided matrix product `A * X * B` as a sum weighted by the
Kronecker product `A ⊗ₖ Bᵀ`. -/
theorem mul_mul_apply_eq_sum_kronecker_transpose {R m₁ m₂ n₁ n₂ : Type*} [CommSemiring R]
    [Fintype m₂] [Fintype n₂] (A : Matrix m₁ m₂ R) (X : Matrix m₂ n₂ R) (B : Matrix n₂ n₁ R)
    (p : m₁) (q : n₁) :
    (A * X * B) p q = ∑ k : m₂ × n₂, (A ⊗ₖ Bᵀ) (p, q) k * X k.1 k.2 := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul, kroneckerMap_apply, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _

/-- Pairing two vectors against `1 ⊗ₖ A` sums the pairings against `A` on the blocks. -/
theorem dotProduct_one_kronecker_mulVec {R m n n' : Type*} [NonAssocSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype n'] (A : Matrix n n' R)
    (x : m × n → R) (y : m × n' → R) :
    x ⬝ᵥ (((1 : Matrix m m R) ⊗ₖ A) *ᵥ y) =
      ∑ i, (fun j ↦ x (i, j)) ⬝ᵥ (A *ᵥ fun j ↦ y (i, j)) := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_eq]

/-- Entrywise evaluation of `(1 ⊗ₖ A) *ᵥ w`: the `(i₁, i₂)` entry applies `A` to the slice
`w (i₁, ·)`. -/
theorem one_kronecker_mulVec_apply {R m n n' : Type*} [NonAssocSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n'] (A : Matrix n n' R)
    (w : m × n' → R) (i : m × n) :
    (((1 : Matrix m m R) ⊗ₖ A) *ᵥ w) i = ∑ y₂ : n', A i.snd y₂ * w (i.fst, y₂) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp [kroneckerMap_apply, Matrix.one_apply]

/-- A Kronecker product acts on a product vector componentwise:
`((A ⊗ₖ B) *ᵥ (fun p ↦ x p.1 * y p.2)) (i, j) = (A *ᵥ x) i * (B *ᵥ y) j`. -/
theorem kronecker_mulVec_mul {R m n m' n' : Type*} [CommSemiring R] [Fintype n] [Fintype n']
    (A : Matrix m n R) (B : Matrix m' n' R) (x : n → R) (y : n' → R) :
    (A ⊗ₖ B) *ᵥ (fun p ↦ x p.1 * y p.2) = fun p ↦ (A *ᵥ x) p.1 * (B *ᵥ y) p.2 := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _

/-- **Matrices are determined by their action on product vectors**: `X` and `Y` are equal if and
only if `X *ᵥ (a ⊗ b) = Y *ᵥ (a ⊗ b)` for all `a` and `b`. -/
theorem forall_mulVec_mul_eq_iff_eq {R l m n : Type*} [NonAssocSemiring R] [Fintype m] [Fintype n]
    {X Y : Matrix l (m × n) R} :
    (∀ (a : m → R) (b : n → R), X *ᵥ (fun p ↦ a p.1 * b p.2) = Y *ᵥ (fun p ↦ a p.1 * b p.2)) ↔
      X = Y := by
  classical
  refine ⟨fun h ↦ Matrix.ext_col fun p ↦ ?_, fun h a b ↦ by rw [h]⟩
  simpa only [Pi.single_mul_single_prod, mul_one, mulVec_single_one] using
    h (Pi.single p.1 1) (Pi.single p.2 1)

/-- The product `N * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁)` with a Kronecker sum acts on a product vector `a ⊗ b` by
`N *ᵥ ((A₀ *ᵥ a) ⊗ b) + N *ᵥ (a ⊗ (A₁ *ᵥ b))`. -/
theorem mul_kronecker_one_add_one_kronecker_mulVec_mul {R l m n : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (N : Matrix l (m × n) R)
    (A₀ : Matrix m m R) (A₁ : Matrix n n R) (a : m → R) (b : n → R) :
    (N * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁)) *ᵥ (fun p ↦ a p.1 * b p.2) =
      N *ᵥ (fun p ↦ (A₀ *ᵥ a) p.1 * b p.2) + N *ᵥ (fun p ↦ a p.1 * (A₁ *ᵥ b) p.2) := by
  simp only [← mulVec_mulVec, add_mulVec, mulVec_add, kronecker_mulVec_mul, one_mulVec]

/-- **The bilinear map with matrix `N`**, for a matrix `N` whose columns are indexed by pairs: it
takes `a` and `b` to `N *ᵥ (a ⊗ b)`, for the coordinate tensor `a ⊗ b = fun p ↦ a p.1 * b p.2`
(`Matrix.mulVecLin₂_apply`). It is the bilinear map which Mathlib attaches to the `m × n` matrix of
the columns of `N`, with entries in `l → R` (`Matrix.toLinearMap₂'`). -/
def mulVecLin₂ {R l m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (N : Matrix l (m × n) R) : (m → R) →ₗ[R] (n → R) →ₗ[R] l → R :=
  toLinearMap₂'Aux (RingHom.id R) (RingHom.id R) (of fun i j ↦ N.col (i, j))

/-- The bilinear map with matrix `N` is `N` applied to the coordinate tensor. -/
theorem mulVecLin₂_apply {R l m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (N : Matrix l (m × n) R) (a : m → R) (b : n → R) :
    N.mulVecLin₂ a b = N *ᵥ fun p ↦ a p.1 * b p.2 := by
  classical
  ext k
  rw [mulVecLin₂, toLinearMapₛₗ₂'_aux_eq (R := R), toLinearMapₛₗ₂'_apply]
  simp only [RingHom.id_apply, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply,
    mulVec, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On basis vectors, the bilinear map with matrix `N` takes the entries of `N` as values. -/
@[simp]
theorem mulVecLin₂_single_one_single_one {R l m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (N : Matrix l (m × n) R) (i : m) (j : n) (k : l) :
    N.mulVecLin₂ (Pi.single i 1) (Pi.single j 1) k = N k (i, j) := by
  rw [mulVecLin₂, toLinearMap₂'Aux_single, of_apply, col_apply]

/-- A matrix whose columns are indexed by pairs is determined by its bilinear map. -/
theorem mulVecLin₂_injective {R l m n : Type*} [CommSemiring R] [Fintype m] [Fintype n] :
    Function.Injective (mulVecLin₂ : Matrix l (m × n) R → _) := by
  refine fun M N h ↦ forall_mulVec_mul_eq_iff_eq.1 fun a b ↦ ?_
  rw [← mulVecLin₂_apply, h, mulVecLin₂_apply]

/-- The bilinear map with matrix `A * N` is that with matrix `N`, followed by `A`. -/
theorem mulVecLin₂_mul {R k l m n : Type*} [CommSemiring R] [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix k l R) (N : Matrix l (m × n) R) (a : m → R) (b : n → R) :
    (A * N).mulVecLin₂ a b = A *ᵥ N.mulVecLin₂ a b := by
  simp only [mulVecLin₂_apply, mulVec_mulVec]

/-- The bilinear map with a given matrix is additive in the matrix. -/
theorem mulVecLin₂_add {R l m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (M N : Matrix l (m × n) R) : (M + N).mulVecLin₂ = M.mulVecLin₂ + N.mulVecLin₂ :=
  LinearMap.ext₂ fun a b ↦ by simp only [LinearMap.add_apply, mulVecLin₂_apply, add_mulVec]

/-- The matrix `N * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁)` is that of the bilinear map
`(a, b) ↦ (A₀ a) · b + a · (A₁ b)`, where `a · b` is the bilinear map with matrix `N`. -/
theorem mulVecLin₂_mul_kronecker_one_add_one_kronecker {R l m n : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (N : Matrix l (m × n) R)
    (A₀ : Matrix m m R) (A₁ : Matrix n n R) (a : m → R) (b : n → R) :
    (N * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁)).mulVecLin₂ a b =
      N.mulVecLin₂ (A₀ *ᵥ a) b + N.mulVecLin₂ a (A₁ *ᵥ b) := by
  simp only [mulVecLin₂_apply, mul_kronecker_one_add_one_kronecker_mulVec_mul]

/-- **The Leibniz rule for a bilinear product, in terms of its matrix.** The product
`(a, b) ↦ N *ᵥ (a ⊗ b)` with matrix `N` satisfies the Leibniz rule
`A (a · b) = (A₀ a) · b + a · (A₁ b)` if and only if `N` intertwines `A` with the Kronecker sum of
`A₀` and `A₁`: `A * N = N * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁)`. -/
theorem forall_mulVec_mulVecLin₂_eq_iff_mul_eq_mul_kronecker {R l m n : Type*} [CommSemiring R]
    [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix l l R}
    {A₀ : Matrix m m R} {A₁ : Matrix n n R} {N : Matrix l (m × n) R} :
    (∀ (a : m → R) (b : n → R), A *ᵥ N.mulVecLin₂ a b =
      N.mulVecLin₂ (A₀ *ᵥ a) b + N.mulVecLin₂ a (A₁ *ᵥ b)) ↔
      A * N = N * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁) := by
  simp only [← mulVecLin₂_injective.eq_iff, LinearMap.ext_iff₂,
    mulVecLin₂_mul_kronecker_one_add_one_kronecker, mulVecLin₂_mul A]

/-- **Homotopies of bilinear products, in terms of their matrices.** The products with matrices `N₀`
and `N₁` satisfy `N₁(a, b) = N₀(a, b) + A (T(a, b)) + T(A₀ a, b) + T(a, A₁ b)`, for the bilinear map
with matrix `T`, if and only if `N₁ = N₀ + (A * T + T * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁))`. -/
theorem forall_mulVecLin₂_eq_add_iff_eq_add_mul_kronecker {R l m n : Type*} [CommSemiring R]
    [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix l l R}
    {A₀ : Matrix m m R} {A₁ : Matrix n n R} {N₀ N₁ T : Matrix l (m × n) R} :
    (∀ (a : m → R) (b : n → R), N₁.mulVecLin₂ a b = N₀.mulVecLin₂ a b + (A *ᵥ T.mulVecLin₂ a b +
      (T.mulVecLin₂ (A₀ *ᵥ a) b + T.mulVecLin₂ a (A₁ *ᵥ b)))) ↔
      N₁ = N₀ + (A * T + T * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁)) := by
  simp only [← mulVecLin₂_injective.eq_iff, LinearMap.ext_iff₂, mulVecLin₂_add,
    LinearMap.add_apply, mulVecLin₂_mul A, mulVecLin₂_mul_kronecker_one_add_one_kronecker]

/-- The entries of the product `N * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁)` with a Kronecker sum. -/
theorem mul_kronecker_one_add_one_kronecker_apply {R l m n : Type*} [NonAssocSemiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (N : Matrix l (m × n) R)
    (A₀ : Matrix m m R) (A₁ : Matrix n n R) (k : l) (i : m) (j : n) :
    (N * (A₀ ⊗ₖ 1 + 1 ⊗ₖ A₁) : Matrix l (m × n) R) k (i, j) =
      ∑ i', N k (i', j) * A₀ i' i + ∑ j', N k (i, j') * A₁ j' j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_add, Finset.sum_add_distrib]

/-- A Kronecker product acts on a vector on `m × p` by applying `B` along the second coordinate
and then `A` along the first: `((A ⊗ₖ B) *ᵥ x) (i, k)` is `A *ᵥ y` at `i`, where `y j` is
`(B *ᵥ x (j, ·)) k`. This is the entrywise form of Mathlib's `Matrix.kronecker_mulVec_vec`. -/
theorem kronecker_mulVec_apply {R l m n p : Type*} [NonUnitalSemiring R] [Fintype m]
    [Fintype p] (A : Matrix l m R) (B : Matrix n p R) (x : m × p → R) (i : l) (k : n) :
    ((A ⊗ₖ B) *ᵥ x) (i, k) = (A *ᵥ fun j ↦ (B *ᵥ fun q ↦ x (j, q)) k) i := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum,
    mul_assoc]

/-- On the vector `x` of entries of an `m × n` matrix, `A ⊗ₖ 1` acts as left multiplication
by `A`: the matrix of `(A ⊗ₖ 1) *ᵥ x` is `A` times the matrix of `x`. -/
theorem of_curry_kronecker_one_mulVec {R l m n : Type*} [Semiring R] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix l m R) (x : m × n → R) :
    of (Function.curry ((A ⊗ₖ (1 : Matrix n n R)) *ᵥ x)) = A * of (Function.curry x) := by
  ext i k
  rw [of_apply, Function.curry_apply, kronecker_mulVec_apply, Matrix.mul_apply]
  simp_rw [one_mulVec]
  simp only [mulVec, dotProduct, of_apply, Function.curry_apply]

/-- On the vector `x` of entries of an `m × n` matrix, `1 ⊗ₖ Bᵀ` acts as right multiplication
by `B`: the matrix of `(1 ⊗ₖ Bᵀ) *ᵥ x` is the matrix of `x` times `B`. -/
theorem of_curry_one_kronecker_transpose_mulVec {R m n p : Type*} [CommSemiring R] [Fintype m]
    [DecidableEq m] [Fintype n] (B : Matrix n p R) (x : m × n → R) :
    of (Function.curry (((1 : Matrix m m R) ⊗ₖ Bᵀ) *ᵥ x)) = of (Function.curry x) * B := by
  ext i k
  rw [of_apply, Function.curry_apply, kronecker_mulVec_apply, one_mulVec, Matrix.mul_apply]
  simp only [mulVec, dotProduct, transpose_apply, of_apply, Function.curry_apply, mul_comm]

/-- The sum of the entries of a Kronecker product is the product of the sums of the entries of
the two factors. -/
theorem sum_sum_kronecker {R l m n p : Type*} [NonUnitalNonAssocSemiring R] [Fintype l]
    [Fintype m] [Fintype n] [Fintype p] (A : Matrix l m R) (B : Matrix n p R) :
    ∑ x, ∑ y, (A ⊗ₖ B) x y = (∑ i, ∑ j, A i j) * ∑ k, ∑ k', B k k' := by
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Finset.sum_mul_sum]

variable {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]

omit [Fintype l] [Fintype m] [DecidableEq m] in
/-- Two block matrices multiply blockwise when the first block ends where the second starts.
Unlike `Matrix.mul_kronecker_mul`, this needs no commutativity: the entries of a matrix unit are
central. -/
theorem single_one_kronecker_mul_single_one_kronecker {l' l'' m' m'' : Type*} [DecidableEq l']
    [DecidableEq l''] [Fintype l'] [Fintype m'] (i : l) (j : l') (k : l'') (X : Matrix m m' R)
    (Y : Matrix m' m'' R) :
    (single i j (1 : R) ⊗ₖ X) * (single j k 1 ⊗ₖ Y) = single i k 1 ⊗ₖ (X * Y) := by
  ext ⟨i', a⟩ ⟨k', c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [single_apply, Matrix.mul_apply, ite_and]
  split_ifs <;> rfl

/-- **A product of block matrices along a chain.** If each block `X t` sits in the block from `b t`
to `a t`, and each starts where the next one ends, then the product is the block of the product of
the `X t`, from the start `b (Fin.last n)` of the last block to the end `a 0` of the first. -/
theorem list_prod_ofFn_single_kronecker {n : ℕ} (a b : Fin (n + 1) → l)
    (X : Fin (n + 1) → Matrix m m R) (h : ∀ i : Fin n, b i.castSucc = a i.succ) :
    (List.ofFn fun t ↦ single (a t) (b t) (1 : R) ⊗ₖ X t).prod =
      single (a 0) (b (Fin.last n)) 1 ⊗ₖ (List.ofFn X).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : b 0 = a (Fin.succ 0) := h 0
    -- Peel off the first block only, so that `ih` applies to the remaining chain.
    rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ a i.succ) (fun i ↦ b i.succ)
      (fun i ↦ X i.succ) (fun i ↦ h i.succ)]
    simp [h0, single_one_kronecker_mul_single_one_kronecker, List.ofFn_succ]

/-- Over a commutative semiring, the bilinear pairing of `A ⊗ₖ B` on pure coordinate tensors
factors as the product of the pairings for `A` and `B`. -/
theorem mul_dotProduct_kronecker_mulVec_mul {R l m n p : Type*} [CommSemiring R]
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix l m R) (B : Matrix n p R) (u : l → R) (v : n → R) (a : m → R) (b : p → R) :
    (fun q ↦ u q.fst * v q.snd) ⬝ᵥ (A ⊗ₖ B) *ᵥ (fun q ↦ a q.fst * b q.snd) =
      (u ⬝ᵥ A *ᵥ a) * (v ⬝ᵥ B *ᵥ b) := by
  rw [kronecker_mulVec_mul]
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  exact mul_mul_mul_comm ..

/-- The Kronecker product of hermitian matrices is hermitian. -/
theorem IsHermitian.kronecker {R m n : Type*} [CommSemiring R] [StarRing R] {B : Matrix m m R}
    {C : Matrix n n R} (hB : B.IsHermitian) (hC : C.IsHermitian) : (B ⊗ₖ C).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, hB.eq, hC.eq]

section Gram

variable {R n n' : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
  {A : Matrix n n R} {B : Matrix n' n' R}

/-- The form `B ⊗ (A⁻¹)ᵀ`, for an invertible hermitian `A`, applied on the left to the Kronecker
product `X ⊗ (U A)ᵀ`, is `(Xᴴ B) ⊗ (Uᴴ)ᵀ`. -/
theorem conjTranspose_kronecker_mul_kronecker [Fintype n'] (hA : A.IsHermitian) (hA' : IsUnit A)
    {a m₁ : Type*} (X : Matrix n' a R) (U : Matrix m₁ n R) :
    (X ⊗ₖ (U * A)ᵀ)ᴴ * (B ⊗ₖ A⁻¹ᵀ) = (Xᴴ * B) ⊗ₖ Uᴴᵀ := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul]
  -- `A⁻¹ (U A)ᴴ = A⁻¹ A Uᴴ = Uᴴ`.
  rw [conjTranspose_mul, hA.eq, ← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA'), Matrix.one_mul]

/-- The form `B ⊗ (A⁻¹)ᵀ`, for an invertible hermitian `A`, on the Kronecker products
`X ⊗ (U A)ᵀ` and `Y ⊗ (W A)ᵀ` is `(Xᴴ B Y) ⊗ (W A Uᴴ)ᵀ`. -/
theorem conjTranspose_kronecker_mul_kronecker_mul_kronecker [Fintype n'] (hA : A.IsHermitian)
    (hA' : IsUnit A) {a b m₁ m₂ : Type*} (X : Matrix n' a R) (Y : Matrix n' b R)
    (U : Matrix m₁ n R) (W : Matrix m₂ n R) :
    (X ⊗ₖ (U * A)ᵀ)ᴴ * (B ⊗ₖ A⁻¹ᵀ) * (Y ⊗ₖ (W * A)ᵀ) = (Xᴴ * B * Y) ⊗ₖ (W * A * Uᴴ)ᵀ := by
  rw [conjTranspose_kronecker_mul_kronecker hA hA', ← mul_kronecker_mul, ← transpose_mul]

end Gram

end Matrix

namespace Matrix

/-- For general square matrices `A` and `B`, the Kronecker summands `A ⊗ I` and `I ⊗ B`
commute. The commutativity of `R` cannot be dropped: over `R = Matrix (Fin 2) (Fin 2) ℝ` with
`V = W = Fin 1`, `A = !![!![0, 1; 0, 0]]` and `B = !![!![0, 0; 1, 0]]`, the two products have
single entries `!![1, 0; 0, 0]` and `!![0, 0; 0, 1]` respectively. -/
theorem commute_kronecker_one_one_kronecker {V W R : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] [CommSemiring R] (A : Matrix V V R) (B : Matrix W W R) :
    Commute (A ⊗ₖ (1 : Matrix W W R)) ((1 : Matrix V V R) ⊗ₖ B) := by
  simp only [Commute, SemiconjBy, ← mul_kronecker_mul, mul_one, one_mul]

/-- A Kronecker product of square matrices factors as `A ⊗ₖ B = (A ⊗ₖ 1) * (1 ⊗ₖ B)`. -/
theorem kronecker_eq_kronecker_one_mul_one_kronecker {V W R : Type*} [DecidableEq V]
    [DecidableEq W] [Fintype V] [Fintype W] [Semiring R] (A : Matrix V V R)
    (B : Matrix W W R) :
    A ⊗ₖ B = (A ⊗ₖ (1 : Matrix W W R)) * ((1 : Matrix V V R) ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.one_apply, ite_mul, mul_ite]

/-- The Kronecker product of two upper triangular matrices is upper triangular for the
lexicographic order on pairs of indices. -/
theorem IsUpperTriangular.kronecker {α m n : Type*} [MulZeroClass α] [Preorder m]
    [Preorder n] {A : Matrix m m α} {B : Matrix n n α} (hA : A.IsUpperTriangular)
    (hB : B.IsUpperTriangular) : (reindex toLex toLex (A ⊗ₖ B)).IsUpperTriangular := by
  intro i j (hji : j < i)
  rw [reindex_apply, submatrix_apply, kroneckerMap_apply]
  rcases Prod.Lex.lt_iff.mp hji with h | ⟨-, h'⟩
  · exact mul_eq_zero_of_left (hA h) _
  · exact mul_eq_zero_of_right _ (hB h')

/-- The Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B` of two upper triangular matrices is upper triangular for
the lexicographic order on pairs of indices. -/
theorem IsUpperTriangular.kronecker_one_add_one_kronecker {α m n : Type*}
    [NonUnitalNonAssocSemiring α] [One α] [Preorder m] [Preorder n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m α} {B : Matrix n n α} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (reindex toLex toLex
      (A ⊗ₖ (1 : Matrix n n α) + (1 : Matrix m m α) ⊗ₖ B)).IsUpperTriangular := by
  have h := (IsUpperTriangular.kronecker hA
      (blockTriangular_one (b := id) : (1 : Matrix n n α).IsUpperTriangular)).add
    (IsUpperTriangular.kronecker
      (blockTriangular_one (b := id) : (1 : Matrix m m α).IsUpperTriangular) hB)
  intro i j hij
  simpa [reindex_apply, submatrix_apply] using h hij

section

variable {R S a b c d e g : Type*} [CommSemiring R] [CommSemiring S]
  [Fintype a] [Fintype c] (f : R →+* S)

/-- Multiply a mapped Kronecker product with a transposed right factor on the left. -/
theorem kronecker_transpose_mul_map_kronecker (P : Matrix d a S) (X : Matrix a b R)
    (Q : Matrix c e S) (Y : Matrix c g R) :
    (P ⊗ₖ Qᵀ) * (X ⊗ₖ Y).map f = (P * X.map f) ⊗ₖ (Yᵀ.map f * Q)ᵀ := by
  rw [map_kronecker, ← mul_kronecker_mul, transpose_map, transpose_mul, transpose_transpose]

end

end Matrix

namespace TauCeti

open Matrix

variable {R C : Type*}

/-- For sign vectors `ε` on `R` and `ε'` on `C`, the signs `(r, c) ↦ ε r * ε' c` on the entries of
`R × C` matrices: the signs of the hermitian form on maps from a space of signs `ε'` to a space of
signs `ε`, the row index `r ∈ R` being a coordinate of the target and the column index `c ∈ C` a
coordinate of the source. -/
def pairSigns (ε : R → ℤˣ) (ε' : C → ℤˣ) (i : R × C) : ℤˣ := ε i.1 * ε' i.2

/-- The sign of `pairSigns ε ε'` at `(r, c)` is `ε r * ε' c`. -/
@[simp]
theorem pairSigns_apply (ε : R → ℤˣ) (ε' : C → ℤˣ) (r : R) (c : C) :
    pairSigns ε ε' (r, c) = ε r * ε' c :=
  (rfl)

/-- Relabelling the rows along `f` and the columns along `g` relabels the pair signs. -/
@[simp]
theorem pairSigns_comp_prodMap {R' C' : Type*} (ε : R → ℤˣ) (ε' : C → ℤˣ) (f : R' → R)
    (g : C' → C) : pairSigns ε ε' ∘ Prod.map f g = pairSigns (ε ∘ f) (ε' ∘ g) :=
  (rfl)

/-- **Splitting the rows splits the pair signs**: if `e : R₁ ⊕ R₂ ≃ R` carries the signs `ε` to
`ε₁` followed by `ε₂`, the induced splitting `(R₁ × C) ⊕ (R₂ × C) ≃ R × C` carries the pair signs
of `ε` and `ε'` to those of `ε₁` and `ε'` followed by those of `ε₂` and `ε'`. -/
theorem pairSigns_comp_sumProdDistrib {R₁ R₂ : Type*} {ε : R → ℤˣ} {ε₁ : R₁ → ℤˣ}
    {ε₂ : R₂ → ℤˣ} {e : R₁ ⊕ R₂ ≃ R} (h : ε ∘ e = Sum.elim ε₁ ε₂) (ε' : C → ℤˣ) :
    pairSigns ε ε' ∘ (Equiv.sumProdDistrib R₁ R₂ C).symm.trans (e.prodCongr (.refl C)) =
      Sum.elim (pairSigns ε₁ ε') (pairSigns ε₂ ε') := by
  have h' (i : R₁ ⊕ R₂) : ε (e i) = Sum.elim ε₁ ε₂ i := congrFun h i
  ext (⟨i, j⟩ | ⟨i, j⟩) : 1 <;> simp [h']

/-- **Splitting the columns splits the pair signs**: if `e : C₁ ⊕ C₂ ≃ C` carries the signs `ε'` to
`ε₁` followed by `ε₂`, the induced splitting `(R × C₁) ⊕ (R × C₂) ≃ R × C` carries the pair signs
of `ε` and `ε'` to those of `ε` and `ε₁` followed by those of `ε` and `ε₂`. -/
theorem pairSigns_comp_prodSumDistrib {C₁ C₂ : Type*} (ε : R → ℤˣ) {ε' : C → ℤˣ}
    {ε₁ : C₁ → ℤˣ} {ε₂ : C₂ → ℤˣ} {e : C₁ ⊕ C₂ ≃ C} (h : ε' ∘ e = Sum.elim ε₁ ε₂) :
    pairSigns ε ε' ∘ (Equiv.prodSumDistrib R C₁ C₂).symm.trans ((Equiv.refl R).prodCongr e) =
      Sum.elim (pairSigns ε ε₁) (pairSigns ε ε₂) := by
  have h' (i : C₁ ⊕ C₂) : ε' (e i) = Sum.elim ε₁ ε₂ i := congrFun h i
  ext (⟨i, j⟩ | ⟨i, j⟩) : 1 <;> simp [h']

/-- Transposing the indices exchanges the two sign vectors. -/
@[simp]
theorem pairSigns_swap (ε : R → ℤˣ) (ε' : C → ℤˣ) (p : R × C) :
    pairSigns ε' ε p.swap = pairSigns ε ε' p := by
  obtain ⟨i, j⟩ := p
  simp [mul_comm]

/-- Transposing the indices and reversing the column signs negates the pair sign. -/
theorem pairSigns_neg_swap (ε : R → ℤˣ) (ε' : C → ℤˣ) (p : R × C) :
    pairSigns (-ε') ε p.swap = -pairSigns ε ε' p := by
  rw [pairSigns_swap]
  obtain ⟨i, j⟩ := p
  simp

/-- Negating the column signs negates the pair signs. -/
@[simp]
theorem pairSigns_neg_right (ε : R → ℤˣ) (ε' : C → ℤˣ) : pairSigns ε (-ε') = -pairSigns ε ε' :=
  funext fun p ↦ (pairSigns_swap ε (-ε') p).symm.trans (pairSigns_neg_swap ε ε' p)

/-- The diagonal matrix of the signs `pairSigns ε ε'` is the Kronecker product of the diagonal
matrices of `ε` and of `ε'`. -/
theorem diagonal_pairSigns {A : Type*} [NonAssocRing A] [DecidableEq R] [DecidableEq C]
    (ε : R → ℤˣ) (ε' : C → ℤˣ) :
    diagonal (fun i ↦ ((pairSigns ε ε' i : ℤ) : A)) =
      diagonal (fun r ↦ ((ε r : ℤ) : A)) ⊗ₖ diagonal (fun c ↦ ((ε' c : ℤ) : A)) := by
  rw [diagonal_kronecker_diagonal]
  congr 1
  ext ⟨r, c⟩
  rw [pairSigns_apply, Units.val_mul, Int.cast_mul]

end TauCeti

namespace Matrix

open scoped Kronecker

/-- Kronecker product as a biadditive map. -/
def kroneckerAddMonoidHom {R m n : Type*}
    {m' n' : Type*} [NonUnitalNonAssocSemiring R] :
    Matrix m n R →+ Matrix m' n' R →+ Matrix (m × m') (n × n') R :=
  LinearMap.toAddMonoidHom'.comp
    (Matrix.kroneckerMapBilinear (LinearMap.mul ℕ R)).toAddMonoidHom

@[simp] theorem kroneckerAddMonoidHom_apply {R m n : Type*}
    {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix m n R) (B : Matrix m' n' R) : kroneckerAddMonoidHom A B = A ⊗ₖ B := (rfl)

end Matrix
