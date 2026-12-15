/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Block

/-!
# Cayley's Pfaffian identity

The square of the Pfaffian of an alternating matrix is its determinant. The proof uses
congruence to turn the block diagonal matrix with blocks `A` and `-A` into an off-diagonal
block matrix. This first gives the identity for a generic alternating matrix over an integer
polynomial ring, where the powers of two introduced by the congruence can be cancelled.
Specializing the indeterminates gives the identity over every commutative ring.
-/

public section

open scoped Matrix
open Sum.Lex

namespace Matrix

variable {α R : Type*} [CommRing R] [LinearOrder α] [Fintype α]

private lemma neg_one_pow_two_mul_sub_one_div_two (k : ℕ) :
    (-1 : ℤ) ^ (2 * k * (2 * k - 1) / 2) = (-1) ^ k := by
  rcases k with _ | k
  · simp
  · have hsucc : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hmul : 2 * (k + 1) * (2 * k + 1) = (k + 1) * (2 * k + 1) * 2 := by ring
    rw [hsucc, hmul, Nat.mul_div_cancel _ two_pos, pow_mul', Odd.neg_one_pow ⟨k, by ring⟩]

private lemma fromBlocks_one_det_and_mul {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (hAs : Aᵀ = -A) :
    let Q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := fromBlocks 1 1 1 (-1)
    let D : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := fromBlocks A 0 0 (-A)
    Q.det = (-2 : R) ^ m ∧ Qᵀ * D * Q = fromBlocks 0 ((2 : R) • A) (-((2 : R) • A)ᵀ) 0 := by
  intro Q D
  refine ⟨?_, ?_⟩
  · have h22 : (-1 : Matrix (Fin m) (Fin m) R) + -1 = (-2 : R) • 1 := Matrix.ext fun i j ↦ by
      by_cases h : i = j
      · simp [h]; ring
      · simp [h]
    have htri : fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 (-1) 1 * Q =
        fromBlocks 1 1 0 ((-2 : R) • 1) := by
      simp only [Q, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, neg_one_mul,
        Matrix.zero_mul, add_zero, neg_add_cancel, h22]
    have hmul := congrArg Matrix.det htri
    rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul, one_mul,
      det_smul, det_one, Fintype.card_fin] at hmul
    simpa [smul_eq_mul, mul_one] using hmul
  · simp only [Q, D, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_neg,
      Matrix.mul_one, Matrix.one_mul, neg_one_mul, mul_neg, mul_zero, add_zero, zero_add]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [hAs, two_smul]

private noncomputable def genericAlternating (m : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial {p : Fin m × Fin m // p.1 < p.2} ℤ) :=
  ofStrictUpper MvPolynomial.X

private theorem pfaffian_sq_even_generic (k : ℕ) :
    let S := MvPolynomial {p : Fin (2 * k) × Fin (2 * k) // p.1 < p.2} ℤ
    let A₀ : Matrix (Fin (2 * k)) (Fin (2 * k)) S := genericAlternating (2 * k)
    A₀.pfaffian ^ 2 = A₀.det := by
  intro S A₀
  let Q : Matrix (Fin (2 * k) ⊕ Fin (2 * k)) (Fin (2 * k) ⊕ Fin (2 * k)) S :=
    fromBlocks 1 1 1 (-1)
  let D : Matrix (Fin (2 * k) ⊕ Fin (2 * k)) (Fin (2 * k) ⊕ Fin (2 * k)) S :=
    fromBlocks A₀ 0 0 (-A₀)
  have hAs : A₀ᵀ = -A₀ := transpose_ofStrictUpper _
  have hAs' (i j : Fin (2 * k)) : A₀ j i = -A₀ i j := by
    simpa using congrArg (fun M : Matrix _ _ S ↦ M i j) hAs
  have hDs : Dᵀ = -D := Matrix.ext fun i j ↦ by
    rcases i with i | i <;> rcases j with j | j
    · simpa [D] using hAs' i j
    · simp [D]
    · simp [D]
    · simpa [D] using congrArg Neg.neg (hAs' i j)
  have hDd : ∀ i, D i i = 0 := fun i ↦ by
    rcases i with i | i <;>
      simp only [D, fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.neg_apply, A₀,
        genericAlternating, ofStrictUpper_apply_diag, neg_zero]
  obtain ⟨hQdet, hQDQ⟩ := fromBlocks_one_det_and_mul A₀ hAs
  -- Apply congruence with the transpose of the block change-of-basis matrix.
  have hcong := pfaffian_mul_mul_transpose (Q.submatrix ofLex ofLex)ᵀ (D.submatrix ofLex ofLex)
    (by rw [transpose_submatrix, hDs]; rfl) (fun i ↦ hDd (ofLex i))
  have hneg : -A₀ = (-1 : S) • A₀ := (neg_one_smul S A₀).symm
  have hhalf : (2 * k) / 2 = k := by omega
  rw [transpose_transpose, det_transpose, transpose_submatrix,
    submatrix_mul_equiv _ _ ofLex ofLex ofLex, submatrix_mul_equiv _ _ ofLex ofLex ofLex, hQDQ,
    det_submatrix_equiv_self ofLex, hQdet, pfaffian_fromBlocks_offDiagonal,
    pfaffian_fromBlocks_zero₁₂, hneg, pfaffian_smul, Fintype.card_fin, hhalf, det_smul,
    Fintype.card_fin] at hcong
  have hsign : (-2 : S) ^ (2 * k) = (2 : S) ^ (2 * k) := by
    rw [neg_pow, pow_mul (-1 : S), neg_one_sq, one_pow, one_mul]
  have hunit : (-1 : S) ^ (2 * k * (2 * k - 1) / 2) = (-1 : S) ^ k := by
    simpa using congrArg (Int.cast : ℤ → S) (neg_one_pow_two_mul_sub_one_div_two k)
  rw [hsign, hunit] at hcong
  have hfactor : ((2 : S) ^ (2 * k) * (-1 : S) ^ k) * A₀.pfaffian ^ 2 =
      ((2 : S) ^ (2 * k) * (-1 : S) ^ k) * A₀.det := by linear_combination -hcong
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ two_ne_zero)
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hfactor

private theorem pfaffian_sq_fin {R : Type*} [CommRing R] (m : ℕ) (A : Matrix (Fin m) (Fin m) R)
    (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0) : A.pfaffian ^ 2 = A.det := by
  let S := MvPolynomial {p : Fin m × Fin m // p.1 < p.2} ℤ
  let A₀ : Matrix (Fin m) (Fin m) S := genericAlternating m
  have hgen : A₀.pfaffian ^ 2 = A₀.det := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
    · have hm : m = 2 * k := by omega
      subst hm; exact pfaffian_sq_even_generic k
    · rw [pfaffian_eq_zero_of_odd_card _ (by simpa using hodd), zero_pow two_ne_zero]
      have hAs₀ : A₀ᵀ = -A₀ := transpose_ofStrictUpper _
      have hdet := det_transpose A₀
      rw [hAs₀, det_neg, Fintype.card_fin, Odd.neg_one_pow hodd, neg_one_mul] at hdet
      have h2 : (2 : S) * A₀.det = 0 := by linear_combination -hdet
      exact (eq_zero_of_ne_zero_of_mul_left_eq_zero two_ne_zero h2).symm
  let φ : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p ↦ A p.val.1 p.val.2)
  have hAmap : A₀.map φ = A := ext_of_lt_of_transpose_eq_neg
    (transpose_map_of_transpose_eq_neg φ (transpose_ofStrictUpper _)) hAs
    (fun i ↦ by simp [A₀, genericAlternating]) hAd
    (fun i j h ↦ by
      simpa only [Matrix.map_apply, A₀, genericAlternating,
        ofStrictUpper_apply_of_lt _ ⟨(i, j), h⟩, φ] using
        (MvPolynomial.eval₂Hom_X' (Int.castRingHom R) (fun p ↦ A p.val.1 p.val.2)
          (⟨(i, j), h⟩ : {p : Fin m × Fin m // p.1 < p.2})))
  have hres := congrArg φ hgen
  rwa [map_pow, ← pfaffian_map, hAmap, RingHom.map_det, RingHom.mapMatrix_apply, hAmap] at hres

/-- **Cayley's theorem.** For an alternating matrix `A` (`Aᵀ = -A` with zero diagonal) over any
commutative ring, `A.pfaffian ^ 2 = A.det`. -/
theorem pfaffian_sq (A : Matrix α α R) (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0) :
    A.pfaffian ^ 2 = A.det := by
  let e := Fintype.orderIsoFinOfCardEq α rfl
  rw [← pfaffian_submatrix_orderIso A e, ← det_submatrix_equiv_self e.toEquiv A]
  exact pfaffian_sq_fin (Fintype.card α) (A.submatrix e e)
    (by ext i j; simpa using congrArg (fun M : Matrix α α R ↦ M (e i) (e j)) hAs)
    fun i ↦ hAd (e i)

/-- An alternating matrix has a unit Pfaffian if and only if its determinant is a unit. -/
theorem isUnit_pfaffian_iff_isUnit_det (A : Matrix α α R) (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0) :
    IsUnit A.pfaffian ↔ IsUnit A.det := by
  rw [← pfaffian_sq A hAs hAd, isUnit_pow_iff two_ne_zero]

/-- Over a reduced ring, an alternating matrix has nonzero Pfaffian if and only if its determinant
is nonzero. -/
theorem pfaffian_ne_zero_iff_det_ne_zero [IsReduced R] (A : Matrix α α R) (hAs : Aᵀ = -A)
    (hAd : ∀ i, A i i = 0) : A.pfaffian ≠ 0 ↔ A.det ≠ 0 := by
  simp_rw [← pfaffian_sq A hAs hAd, ne_eq, pow_eq_zero_iff two_ne_zero]

end Matrix
