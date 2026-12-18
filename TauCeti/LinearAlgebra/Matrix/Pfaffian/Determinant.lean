/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Block

/-!
# Cayley's Pfaffian identity

For a matrix with `Aᵀ = -A` and zero diagonal over a commutative ring, the square of its
Pfaffian is its determinant. Thus its Pfaffian is a unit if and only if its determinant is a unit.
Over a reduced ring they also vanish simultaneously.

The proof uses congruence to turn the block diagonal matrix with blocks `A` and `-A` into an
off-diagonal block matrix. This gives the identity for a generic alternating matrix over an
integer polynomial ring, where the powers of two introduced by congruence can be cancelled.
Specializing the indeterminates gives the identity over every commutative ring.
-/

public section

open scoped Matrix
open Sum.Lex

namespace Matrix

variable {α R : Type*} [CommRing R] [LinearOrder α] [Fintype α]

private lemma det_fromBlocks_one_one_one_neg_one (m : ℕ) :
    (fromBlocks 1 1 1 (-1) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R).det = (-2 : R) ^ m := by
  have hblock : (1 : Matrix (Fin m) (Fin m) R) * (-1) - 1 * 1 = (-2 : R) • 1 := by
    rw [Matrix.one_mul, Matrix.one_mul, neg_smul, two_smul, neg_add_rev, sub_eq_add_neg]
  rw [det_fromBlocks_of_commute (Commute.refl _), hblock, det_smul, det_one, Fintype.card_fin,
    mul_one]

private lemma transpose_fromBlocks_one_one_one_neg_one_mul_mul {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (hAs : Aᵀ = -A) :
    (fromBlocks 1 1 1 (-1) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)ᵀ * fromBlocks A 0 0 (-A) *
        fromBlocks 1 1 1 (-1) = fromBlocks 0 ((2 : R) • A) (-((2 : R) • A)ᵀ) 0 := by
  simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_neg,
    Matrix.mul_one, Matrix.one_mul, neg_one_mul, mul_neg, mul_zero, add_zero, zero_add]
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;> simp [hAs, two_smul]

private noncomputable def genericAlternating (m : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial {p : Fin m × Fin m // p.1 < p.2} ℤ) :=
  ofStrictUpper MvPolynomial.X

private theorem pfaffian_sq_even_generic (k : ℕ) :
    (genericAlternating (2 * k)).pfaffian ^ 2 = (genericAlternating (2 * k)).det := by
  let S := MvPolynomial {p : Fin (2 * k) × Fin (2 * k) // p.1 < p.2} ℤ
  let A₀ : Matrix (Fin (2 * k)) (Fin (2 * k)) S := genericAlternating (2 * k)
  change A₀.pfaffian ^ 2 = A₀.det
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
  have hQdet : Q.det = (-2 : S) ^ (2 * k) := det_fromBlocks_one_one_one_neg_one _
  have hQDQ : Qᵀ * D * Q = fromBlocks 0 ((2 : S) • A₀) (-((2 : S) • A₀)ᵀ) 0 :=
    transpose_fromBlocks_one_one_one_neg_one_mul_mul A₀ hAs
  have hhalf : (2 * k) / 2 = k := by omega
  have hoff : ((fromBlocks 0 ((2 : S) • A₀) (-((2 : S) • A₀)ᵀ) 0).submatrix
      ofLex ofLex).pfaffian = (-1 : S) ^ k * ((2 : S) ^ (2 * k) * A₀.det) := by
    rw [pfaffian_fromBlocks_offDiagonal, det_smul, Fintype.card_fin,
      ← Nat.choose_two_right, Nat.neg_one_pow_choose_two, hhalf]
  have hdiag : (D.submatrix ofLex ofLex).pfaffian =
      A₀.pfaffian * ((-1 : S) ^ k * A₀.pfaffian) := by
    dsimp only [D]
    rw [pfaffian_fromBlocks_zero₁₂, ← neg_one_smul S A₀, pfaffian_smul,
      Fintype.card_fin, hhalf]
  -- Apply congruence with the transpose of the block change-of-basis matrix.
  have hcong := pfaffian_mul_mul_transpose (Q.submatrix ofLex ofLex)ᵀ (D.submatrix ofLex ofLex)
    (transpose_submatrix_of_transpose_eq_neg hDs _) (fun i ↦ hDd (ofLex i))
  have hsign : (-2 : S) ^ (2 * k) = (2 : S) ^ (2 * k) := by
    rw [neg_pow, pow_mul (-1 : S), neg_one_sq, one_pow, one_mul]
  simp only [transpose_transpose, det_transpose, transpose_submatrix, submatrix_mul_equiv,
    det_submatrix_equiv_self] at hcong
  rw [hQDQ, hQdet, hoff, hdiag, hsign] at hcong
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
  have hAmap : A₀.map φ = A :=
    map_ofStrictUpper_eq φ MvPolynomial.X hAs hAd (MvPolynomial.eval₂Hom_X' _ _)
  have hres := congrArg φ hgen
  rwa [map_pow, ← pfaffian_map, hAmap, RingHom.map_det, RingHom.mapMatrix_apply, hAmap] at hres

/-- **Cayley's theorem.** For an alternating matrix `A` (`Aᵀ = -A` with zero diagonal) over any
commutative ring, `A.pfaffian ^ 2 = A.det`. -/
theorem pfaffian_sq (A : Matrix α α R) (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0) :
    A.pfaffian ^ 2 = A.det := by
  let e := Fintype.orderIsoFinOfCardEq α rfl
  rw [← pfaffian_submatrix_orderIso A e, ← det_submatrix_equiv_self e.toEquiv A]
  exact pfaffian_sq_fin (Fintype.card α) (A.submatrix e e)
    (transpose_submatrix_of_transpose_eq_neg hAs _)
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
