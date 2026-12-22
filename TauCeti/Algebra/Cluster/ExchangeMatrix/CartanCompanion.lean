/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Order.Ring.Abs

/-!
# Cartan companions of integer matrices

The Cartan companion has diagonal entries two and off-diagonal entries `-|bᵢⱼ|`.
Every positive skew-symmetrizer of an exchange matrix symmetrizes its companion, and conversely
weights symmetrizing the companion skew-symmetrize the matrix.
The construction commutes with transposition and injective simultaneous restriction; its
block formula applies even when the off-diagonal blocks are nonzero. Source or sink mutation
preserves the companion. No finite-index
hypothesis is needed except for the matrix product with a diagonal symmetrizer.
`Matrix.IsSkewSymmetrizer.toSymmetrizableDatum` packages the Cartan companion and positive
symmetrizer as a `TauCeti.SymmetrizableDatum`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1.
-/

public section

namespace Matrix

variable {K : Type*} [DecidableEq K]

/-- The Cartan companion of an integer matrix has diagonal two and negative absolute
values off the diagonal. -/
def cartanCompanion (B : Matrix K K ℤ) : Matrix K K ℤ :=
  of fun i j ↦ if i = j then 2 else -|B i j|

/-- The entries of the Cartan companion. -/
@[grind =]
theorem cartanCompanion_apply (B : Matrix K K ℤ) (i j : K) :
    B.cartanCompanion i j = if i = j then 2 else -|B i j| := by rfl

/-- The diagonal entries of a Cartan companion are two. -/
@[simp]
theorem cartanCompanion_apply_self (B : Matrix K K ℤ) (i : K) :
    B.cartanCompanion i i = 2 := by simp [cartanCompanion_apply]

/-- An off-diagonal entry of a Cartan companion is the negative absolute value. -/
@[simp]
theorem cartanCompanion_apply_of_ne (B : Matrix K K ℤ) {i j : K} (hij : i ≠ j) :
    B.cartanCompanion i j = -|B i j| := by simp [cartanCompanion_apply, hij]

/-- The product of transposed off-diagonal companion entries is the absolute value of the
original entry product. -/
theorem cartanCompanion_apply_mul_apply_of_ne (B : Matrix K K ℤ) {i j : K} (hij : i ≠ j) :
    B.cartanCompanion i j * B.cartanCompanion j i = |B i j * B j i| := by
  simp only [cartanCompanion_apply_of_ne _ hij, cartanCompanion_apply_of_ne _ hij.symm,
    neg_mul_neg, abs_mul]

/-- A companion entry vanishes exactly at an off-diagonal zero of the original matrix. -/
@[simp]
theorem cartanCompanion_apply_eq_zero_iff (B : Matrix K K ℤ) (i j : K) :
    B.cartanCompanion i j = 0 ↔ i ≠ j ∧ B i j = 0 := by
  by_cases hij : i = j <;> simp [hij]

/-- Off-diagonal entries of the Cartan companion are nonpositive. -/
theorem cartanCompanion_nonpos_of_ne (B : Matrix K K ℤ) {i j : K} (hij : i ≠ j) :
    B.cartanCompanion i j ≤ 0 := by simp [hij]

/-- The companion of the zero matrix is diagonal with entries two. -/
@[simp]
theorem cartanCompanion_zero : (0 : Matrix K K ℤ).cartanCompanion = diagonal (fun _ ↦ 2) := by
  ext i j
  simp [cartanCompanion_apply, diagonal_apply]

/-- Negating a matrix does not change its Cartan companion. -/
@[simp]
theorem cartanCompanion_neg (B : Matrix K K ℤ) : (-B).cartanCompanion = B.cartanCompanion := by
  ext i j
  simp [cartanCompanion_apply]

/-- The Cartan companion commutes with transposition. -/
theorem transpose_cartanCompanion (B : Matrix K K ℤ) :
    B.cartanCompanionᵀ = Bᵀ.cartanCompanion := by
  ext i j
  simp [cartanCompanion_apply, eq_comm]

/-- Simultaneous restriction along an injective map commutes with taking companions. -/
theorem cartanCompanion_submatrix {L : Type*} [DecidableEq L] (B : Matrix K K ℤ)
    {e : L → K} (he : Function.Injective e) :
    (B.submatrix e e).cartanCompanion = B.cartanCompanion.submatrix e e := by
  ext i j
  simp [cartanCompanion_apply, he.eq_iff]

/-- The companion of a block matrix takes companions on its diagonal blocks and negative
entrywise absolute values on its off-diagonal blocks. -/
@[simp]
theorem cartanCompanion_fromBlocks {L : Type*} [DecidableEq L]
    (A : Matrix K K ℤ) (B : Matrix K L ℤ) (C : Matrix L K ℤ) (D : Matrix L L ℤ) :
    (fromBlocks A B C D).cartanCompanion =
      fromBlocks A.cartanCompanion (B.map fun z ↦ -|z|) (C.map fun z ↦ -|z|)
        D.cartanCompanion := by
  ext (i | i) (j | j) <;> simp [cartanCompanion_apply]

namespace IsSkewSymmetrizer

/-- A source or sink mutation preserves the Cartan companion. -/
theorem cartanCompanion_matrixMutation_of_row_nonneg_or_nonpos
    {B : Matrix K K ℤ} {s : K → ℤ} (h : B.IsSkewSymmetrizer s) (k : K)
    (hk : (∀ l, 0 ≤ B k l) ∨ ∀ l, B k l ≤ 0) :
    (TauCeti.matrixMutation (Function.Embedding.refl K) B k).cartanCompanion =
      B.cartanCompanion := by
  ext i j
  simp only [cartanCompanion_apply]
  split_ifs with hij
  · rfl
  · rw [h.matrixMutation_apply_of_row_nonneg_or_nonpos k i j hk]
    split_ifs <;> simp


/-- A positive skew-symmetrizer gives symmetric weighted entries in the Cartan companion. -/
theorem mul_cartanCompanion_apply {B : Matrix K K ℤ} {s : K → ℤ}
    (h : B.IsSkewSymmetrizer s) (i j : K) :
    s i * B.cartanCompanion i j = s j * B.cartanCompanion j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · have habs := congrArg abs (h.mul_apply i j)
    simp only [abs_mul, abs_of_pos (h.pos i), abs_of_pos (h.pos j), abs_neg] at habs
    simpa [hij, Ne.symm hij] using congrArg Neg.neg habs

/-- Converse of `Matrix.IsSkewSymmetrizer.mul_cartanCompanion_apply`: for a skew-symmetrizable
matrix `B`, weights `d` for which the weighted Cartan companion `d i * B.cartanCompanion i j` is
symmetric make `d i * B i j` skew-symmetric. Skew-symmetrizability is what gives `B i j` and
`B j i` opposite signs. -/
theorem mul_apply_eq_neg_of_mul_cartanCompanion_eq {R : Type*} [Ring R] {B : Matrix K K ℤ}
    {s : K → ℤ} (h : B.IsSkewSymmetrizer s) {d : K → R}
    (hd : ∀ i j, d i * (B.cartanCompanion i j : R) = d j * (B.cartanCompanion j i : R))
    (i j : K) : d i * (B i j : R) = -(d j * (B j i : R)) := by
  have hsym := hd i j
  by_cases hij : i = j
  · subst hij; simp [h.apply_self i]
  rcases lt_trichotomy (B i j) 0 with hneg | hz | hpos
  · have hji : 0 < B j i := (h.apply_pos_iff (i := j) (j := i)).mpr hneg
    simp only [cartanCompanion_apply_of_ne _ hij, cartanCompanion_apply_of_ne _ (Ne.symm hij),
      abs_of_neg hneg, abs_of_pos hji, neg_neg, Int.cast_neg, mul_neg] at hsym
    exact hsym
  · simp [hz, h.apply_eq_zero_iff.mp hz]
  · have hji : B j i < 0 := h.apply_pos_iff.mp hpos
    simp only [cartanCompanion_apply_of_ne _ hij, cartanCompanion_apply_of_ne _ (Ne.symm hij),
      abs_of_pos hpos, abs_of_neg hji, neg_neg, Int.cast_neg, mul_neg] at hsym
    rw [← hsym, neg_neg]

/-- Scaling the rows of the Cartan companion by a positive skew-symmetrizer gives a
symmetric matrix. -/
theorem isSymm_diagonal_mul_cartanCompanion [Fintype K] {B : Matrix K K ℤ} {s : K → ℤ}
    (h : B.IsSkewSymmetrizer s) : (diagonal s * B.cartanCompanion).IsSymm := by
  ext i j
  simpa only [transpose_apply, diagonal_mul] using h.mul_cartanCompanion_apply j i

/-- Package the Cartan companion of a skew-symmetrizable integer matrix as a
`TauCeti.SymmetrizableDatum`. -/
def toSymmetrizableDatum {B : Matrix K K ℤ} {s : K → ℤ} (h : B.IsSkewSymmetrizer s) :
    TauCeti.SymmetrizableDatum K where
  cartan := B.cartanCompanion
  isGeneralizedCartan :=
    { diag := B.cartanCompanion_apply_self
      offDiag_nonpos := fun _ _ hij ↦ B.cartanCompanion_nonpos_of_ne hij
      zero_comm := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · simp only [cartanCompanion_apply_of_ne _ hij, cartanCompanion_apply_of_ne _ (Ne.symm hij),
            neg_eq_zero, abs_eq_zero, h.apply_eq_zero_iff] }
  symmetrizer i := (s i).toNat
  symmetrizer_pos i := Int.pos_iff_toNat_pos.mp (h.pos i)
  symmetrizes i j := by
    rw [Int.toNat_of_nonneg (h.pos i).le, Int.toNat_of_nonneg (h.pos j).le]
    exact h.mul_cartanCompanion_apply i j

/-- The Cartan matrix of `h.toSymmetrizableDatum` is `B.cartanCompanion`. -/
@[simp]
theorem toSymmetrizableDatum_cartan {B : Matrix K K ℤ} {s : K → ℤ} (h : B.IsSkewSymmetrizer s) :
    h.toSymmetrizableDatum.cartan = B.cartanCompanion := by
  rfl

/-- The symmetrizer of `h.toSymmetrizableDatum` at `i` is `(s i).toNat`. -/
theorem toSymmetrizableDatum_symmetrizer {B : Matrix K K ℤ} {s : K → ℤ}
    (h : B.IsSkewSymmetrizer s) (i : K) :
    h.toSymmetrizableDatum.symmetrizer i = (s i).toNat := by
  rfl

/-- The symmetrizer of `h.toSymmetrizableDatum`, cast to `ℤ`, is `s`. -/
@[simp]
theorem natCast_toSymmetrizableDatum_symmetrizer {B : Matrix K K ℤ} {s : K → ℤ}
    (h : B.IsSkewSymmetrizer s) (i : K) :
    (h.toSymmetrizableDatum.symmetrizer i : ℤ) = s i :=
  Int.toNat_of_nonneg (h.pos i).le

end IsSkewSymmetrizer

end Matrix
