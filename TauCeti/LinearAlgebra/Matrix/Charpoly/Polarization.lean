/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.Data.Fintype.Card.Embedding

/-!
# The coefficients of `det (1 + X A)` and their polarizations

For a square matrix `A` of size `n` over a commutative ring, the coefficient of `X ^ k` in
`det (1 + X A)` is the elementary symmetric function of degree `k` of the eigenvalues, the sum of
the principal minors of size `k`. It is a homogeneous polynomial of degree `k` in `A`. This file
writes it as the diagonal of a multilinear map: the map

`(A₁, …, A_k) ↦ ∑ f : Fin k → n, det (Aᵢ (f i) (f j))`

(`Matrix.charpolyPolarization`) is symmetric, and its value at `(A, …, A)` is `k!` times the
coefficient (`Matrix.charpolyPolarization_apply_const`). No division is needed, so this holds over
every commutative ring; in characteristic zero, the map divided by `k!` is the polarization of the
coefficient.

The determinant `det (1 + X A)` is `Matrix.charpolyRev (-A)`, and the basic properties of its
coefficients used for characteristic classes are read off from those of `Matrix.charpolyRev`: the
values in degree `0` and in the top degree, vanishing above the size, invariance under conjugation,
the product formula for block-diagonal matrices, and the behaviour under scaling, ring homomorphisms
and transposition. The coefficient in degree `1` is the trace, by Mathlib's
`Matrix.coeff_det_one_add_X_smul_one`.

## Main definitions

* `Matrix.charpolyPolarization`: the symmetric multilinear map above.
-/

public section

open Finset Polynomial
open scoped Nat

namespace Matrix

variable {n m R S : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R]
  [CommRing S]

/-! ### Coefficients of `det (1 + X A)` -/

/-- `det (1 + X A)` is the reversed characteristic polynomial of `-A`. -/
theorem det_one_add_X_smul_eq_charpolyRev_neg (A : Matrix n n R) :
    det (1 + (X : R[X]) • A.map C) = (-A).charpolyRev := by
  rw [charpolyRev, Matrix.map_neg _ (map_neg C), smul_neg, sub_neg_eq_add]

/-- The constant coefficient of `det (1 + X A)` is `1`. -/
theorem coeff_zero_det_one_add_X_smul (A : Matrix n n R) :
    (det (1 + (X : R[X]) • A.map C)).coeff 0 = 1 := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, coeff_charpolyRev_zero]

/-- The coefficient of `det (1 + X A)` in degree the size of `A` is the determinant of `A`. -/
theorem coeff_card_det_one_add_X_smul (A : Matrix n n R) :
    (det (1 + (X : R[X]) • A.map C)).coeff (Fintype.card n) = A.det := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, coeff_charpolyRev_card, det_neg, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The coefficients of `det (1 + X A)` vanish above the size of `A`. -/
theorem coeff_det_one_add_X_smul_eq_zero (A : Matrix n n R) {k : ℕ} (hk : Fintype.card n < k) :
    (det (1 + (X : R[X]) • A.map C)).coeff k = 0 := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, coeff_charpolyRev_eq_zero _ hk]

/-- Scaling `A` by `c` multiplies the coefficient of `X ^ k` in `det (1 + X A)` by `c ^ k`. -/
theorem coeff_det_one_add_X_smul_smul (c : R) (A : Matrix n n R) (k : ℕ) :
    (det (1 + (X : R[X]) • (c • A).map C)).coeff k =
      c ^ k * (det (1 + (X : R[X]) • A.map C)).coeff k := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, det_one_add_X_smul_eq_charpolyRev_neg, ← smul_neg,
    charpolyRev_smul, comp_C_mul_X_coeff, mul_comm]

/-- `det (1 + X A)` is unchanged when `A` is conjugated by an invertible matrix. -/
theorem det_one_add_X_smul_units_conj (M : (Matrix n n R)ˣ) (A : Matrix n n R) :
    det (1 + (X : R[X]) • (M.val * A * M.val⁻¹).map C) = det (1 + (X : R[X]) • A.map C) := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, det_one_add_X_smul_eq_charpolyRev_neg,
    ← charpolyRev_units_conj M (-A), Matrix.mul_neg, Matrix.neg_mul]

/-- `det (1 + X A)` is unchanged when `A` is transposed. -/
theorem det_one_add_X_smul_transpose (A : Matrix n n R) :
    det (1 + (X : R[X]) • Aᵀ.map C) = det (1 + (X : R[X]) • A.map C) := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, det_one_add_X_smul_eq_charpolyRev_neg,
    ← transpose_neg, charpolyRev_transpose]

/-- The coefficients of `det (1 + X A)` commute with ring homomorphisms. -/
theorem coeff_det_one_add_X_smul_map (f : R →+* S) (A : Matrix n n R) (k : ℕ) :
    (det (1 + (X : S[X]) • (A.map f).map C)).coeff k =
      f ((det (1 + (X : R[X]) • A.map C)).coeff k) := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, det_one_add_X_smul_eq_charpolyRev_neg,
    ← Matrix.map_neg _ (map_neg f), charpolyRev_map, coeff_map]

/-- **The product formula**: for a block-diagonal matrix, the coefficient of `X ^ k` in
`det (1 + X (A ⊕ D))` is the sum over `i + j = k` of the products of the coefficients of `X ^ i` in
`det (1 + X A)` and of `X ^ j` in `det (1 + X D)`. -/
theorem coeff_det_one_add_X_smul_fromBlocks (A : Matrix n n R) (D : Matrix m m R) (k : ℕ) :
    (det (1 + (X : R[X]) • (fromBlocks A 0 0 D).map C)).coeff k =
      ∑ p ∈ antidiagonal k, (det (1 + (X : R[X]) • A.map C)).coeff p.1 *
        (det (1 + (X : R[X]) • D.map C)).coeff p.2 := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, det_one_add_X_smul_eq_charpolyRev_neg,
    det_one_add_X_smul_eq_charpolyRev_neg, fromBlocks_neg, neg_zero, neg_zero,
    charpolyRev_fromBlocks_zero₂₁, coeff_mul]

/-- For a skew-symmetric matrix, twice the coefficient of `det (1 + X A)` in an odd degree is
zero. -/
theorem two_mul_coeff_det_one_add_X_smul_eq_zero_of_odd {A : Matrix n n R} (hA : Aᵀ = -A) {k : ℕ}
    (hk : Odd k) : 2 * (det (1 + (X : R[X]) • A.map C)).coeff k = 0 := by
  have h := congrArg (fun p : R[X] ↦ p.coeff k) (det_one_add_X_smul_transpose A)
  have h' := coeff_det_one_add_X_smul_smul (-1) A k
  rw [neg_one_smul, ← hA, hk.neg_one_pow, neg_one_mul] at h'
  rw [two_mul]
  nth_rw 1 [← h]
  rw [h', neg_add_cancel]

/-- The coefficients of `det (1 + X A)` for a Hermitian matrix `A` are fixed by the involution. -/
theorem IsHermitian.star_coeff_det_one_add_X_smul [StarRing R] {A : Matrix n n R}
    (hA : A.IsHermitian) (k : ℕ) :
    star ((det (1 + (X : R[X]) • A.map C)).coeff k) =
      (det (1 + (X : R[X]) • A.map C)).coeff k := by
  have h : A.map (starRingEnd R) = Aᵀ := by
    conv_rhs => rw [← hA.eq]
    rfl
  rw [← starRingEnd_apply, ← coeff_det_one_add_X_smul_map, h, det_one_add_X_smul_transpose]

/-! ### Polarization -/

variable (n R) in
/-- The symmetric multilinear map `(A₁, …, A_k) ↦ ∑ f : Fin k → n, det (Aᵢ (f i) (f j))` of square
matrices. Its value at `(A, …, A)` is `k!` times the coefficient of `X ^ k` in `det (1 + X A)`
(`Matrix.charpolyPolarization_apply_const`). -/
def charpolyPolarization (k : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ Matrix n n R) R :=
  ∑ f : Fin k → n, (detRowAlternating (n := Fin k) (R := R)).toMultilinearMap.compLinearMap
    fun i ↦ LinearMap.pi fun j ↦ entryLinearMap R R (f i) (f j)

omit [DecidableEq n] in
theorem charpolyPolarization_apply {k : ℕ} (A : Fin k → Matrix n n R) :
    charpolyPolarization n R k A = ∑ f : Fin k → n, det (of fun i j ↦ A i (f i) (f j)) := by
  simp only [charpolyPolarization, _root_.sum_apply]
  -- Each summand is the determinant of the matrix with rows `j ↦ Aᵢ (f i) (f j)` by definition.
  rfl

omit [DecidableEq n] in
/-- The map `Matrix.charpolyPolarization` is symmetric. -/
theorem charpolyPolarization_comp_perm {k : ℕ} (A : Fin k → Matrix n n R)
    (σ : Equiv.Perm (Fin k)) :
    charpolyPolarization n R k (A ∘ σ) = charpolyPolarization n R k A := by
  rw [charpolyPolarization_apply, charpolyPolarization_apply]
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl n)) _ _ fun f ↦ ?_
  rw [← det_submatrix_equiv_self σ (of fun i j ↦ A i _ _)]
  congr 1
  ext i j
  simp

/-- The value of `Matrix.charpolyPolarization` at `(A, …, A)` is `k!` times the coefficient of
`X ^ k` in `det (1 + X A)`: each principal minor of size `k` is counted once for each order of its
indices. -/
theorem charpolyPolarization_apply_const (A : Matrix n n R) (k : ℕ) :
    charpolyPolarization n R k (fun _ ↦ A) =
      k ! * (det (1 + (X : R[X]) • A.map C)).coeff k := by
  rw [charpolyPolarization_apply, coeff_det_one_add_X_smul_eq_sum_minors, mul_sum]
  -- Tuples that are not injective give a determinant with two equal rows.
  have hinj : ∑ f : Fin k → n, det (of fun i j ↦ A (f i) (f j)) =
      ∑ e : Fin k ↪ n, det (A.submatrix e e) := by
    refine (Fintype.sum_of_injective (fun e : Fin k ↪ n ↦ ⇑e) DFunLike.coe_injective _ _
      (fun f hf ↦ ?_) fun e ↦ rfl).symm
    have hf' : ¬ Function.Injective f := fun h ↦ hf ⟨⟨f, h⟩, rfl⟩
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hf'
    exact det_zero_of_row_eq hne (funext fun l ↦ by simp [hij])
  have hmaps : ∀ e ∈ (univ : Finset (Fin k ↪ n)), univ.map e ∈ powersetCard k (univ : Finset n) :=
    fun e _ ↦ mem_powersetCard.2 ⟨subset_univ _, by simp⟩
  rw [hinj, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun T hT ↦ ?_
  have hfib (e : Fin k ↪ n) (he : e ∈ ({e | univ.map e = T} : Finset (Fin k ↪ n))) :
      det (A.submatrix e e) = det (A.submatrix (Subtype.val : T → n) Subtype.val) := by
    obtain rfl := (mem_filter.1 he).2
    let σ : Fin k ≃ (univ.map e : Finset n) := Equiv.ofBijective
      (fun i ↦ ⟨e i, mem_map_of_mem e (mem_univ i)⟩)
      ⟨fun i j h ↦ e.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
        obtain ⟨i, -, rfl⟩ := mem_map.1 hx
        exact ⟨i, rfl⟩⟩
    rw [← det_submatrix_equiv_self σ, submatrix_submatrix]
    rfl
  rw [sum_congr rfl hfib, sum_const, nsmul_eq_mul]
  congr 2
  have := TauCeti.natCard_embedding_map_univ_eq_factorial (α := Fin k) (t := T)
    (by simpa using (mem_powersetCard.1 hT).2)
  rw [Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  convert this using 2

end Matrix
