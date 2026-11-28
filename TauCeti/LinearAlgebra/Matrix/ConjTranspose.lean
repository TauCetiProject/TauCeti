/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Conjugating the entries of a matrix

Over a commutative star ring, conjugating the entries of a matrix is mapping it through the ring
homomorphism `starRingEnd`, so lemmas about ring homomorphisms apply to it. The entries of an
integral matrix are fixed by conjugation, so over any star ring its conjugate transpose is its
transpose. Over any star semiring, a matrix `x` pulling the sesquilinear form of Gram matrix `A`
back to that of `B` (`star x * A * x = B`) carries pairings for `B` to pairings for `A`.

## Main results

* `Matrix.map_star_eq_map_starRingEnd`: `M.map star = M.map (starRingEnd α)`.
* `Matrix.conjTranspose_map_intCast`: an integral matrix, viewed as a matrix over a star ring
  such as `ℂ`, has `Xᴴ = Xᵀ`.
* `Matrix.conjTranspose_mul_mul_mul_of_star_mul_mul_eq`: if `star x * A * x = B`, then
  `(x F)ᴴ A (x F') = Fᴴ B F'`.
* `Matrix.IsHermitian.transpose_mul_eq_zero_iff`: transposing two Hermitian matrices
  preserves the zero product condition over commutative coefficients.
-/

public section

namespace Matrix

/-- Transposing two Hermitian matrices over commutative coefficients preserves and reflects the
zero product condition. -/
theorem IsHermitian.transpose_mul_eq_zero_iff {n R : Type*} [Fintype n]
    [NonUnitalNonAssocCommSemiring R] [StarRing R] {p q : Matrix n n R}
    (hp : p.IsHermitian) (hq : q.IsHermitian) : pᵀ * qᵀ = 0 ↔ p * q = 0 := by
  rw [← transpose_mul, transpose_eq_zero, ← conjTranspose_eq_zero (M := q * p)]
  simp only [conjTranspose_mul, hp.eq, hq.eq]

variable {l m α : Type*} [CommSemiring α] [StarRing α]

/-- Conjugating the entries of a matrix is mapping it through the ring homomorphism
`starRingEnd α`, so that lemmas about ring homomorphisms, such as `Matrix.map_mul` and
`RingHom.map_det`, apply to it. -/
theorem map_star_eq_map_starRingEnd (M : Matrix l m α) : M.map star = M.map (starRingEnd α) := by
  ext
  exact (starRingEnd_apply _).symm

/-- An integral matrix, viewed as a matrix over a star ring, has `Xᴴ = Xᵀ`. -/
@[simp]
theorem conjTranspose_map_intCast {R : Type*} [Ring R] [StarRing R] (X : Matrix l m ℤ) :
    (X.map ((↑) : ℤ → R))ᴴ = (X.map ((↑) : ℤ → R))ᵀ := by
  ext i j
  simp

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

end Matrix
