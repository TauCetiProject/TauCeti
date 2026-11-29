/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Conjugating the entries of a matrix

Over a commutative star ring, conjugating the entries of a matrix is mapping it through the ring
homomorphism `starRingEnd`, so lemmas about ring homomorphisms apply to it. The entries of an
integral matrix are fixed by conjugation, so over any star ring its conjugate transpose is its
transpose. Over any star semiring, a matrix `x` pulling the sesquilinear form of Gram matrix `A`
back to that of `B` (`star x * A * x = B`) carries pairings for `B` to pairings for `A`.

## Main results

* `Matrix.map_star_eq_map_starRingEnd`: `M.map star = M.map (starRingEnd α)`.
* `Matrix.transpose_map_starRingEnd`: `(M.map (starRingEnd α))ᵀ = Mᴴ`.
* `Matrix.conjTranspose_map_intCast`: an integral matrix, viewed as a matrix over a star ring
  such as `ℂ`, has `Xᴴ = Xᵀ`.
* `Matrix.conjTranspose_mul_mul_mul_of_star_mul_mul_eq`: if `star x * A * x = B`, then
  `(x F)ᴴ A (x F') = Fᴴ B F'`.
* `Matrix.star_dotProduct_mulVec_self_of_skewHermitian`,
  `Matrix.dotProduct_mulVec_self_eq_zero_of_skewHermitian`: quadratic forms of skew-Hermitian
  matrices are skew-adjoint, and vanish when `star` is trivial and addition is torsion-free.
-/

public section

open scoped Matrix

namespace Matrix

section CommSemiring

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

/-- An integral matrix, viewed as a matrix over a star ring, has `Xᴴ = Xᵀ`. -/
@[simp]
theorem conjTranspose_map_intCast {R : Type*} [Ring R] [StarRing R] (X : Matrix l m ℤ) :
    (X.map ((↑) : ℤ → R))ᴴ = (X.map ((↑) : ℤ → R))ᵀ := by
  ext i j
  simp

end CommSemiring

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

/-- Over a star semiring, conjugating `star v ⬝ᵥ (M *ᵥ v)` replaces `M` by `Mᴴ`. -/
theorem star_dotProduct_mulVec_self {n R : Type*} [Fintype n] [NonUnitalSemiring R] [StarRing R]
    (M : Matrix n n R) (v : n → R) :
    star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (Mᴴ *ᵥ v) := by
  rw [← star_dotProduct, star_mulVec, dotProduct_mulVec]

/-- For a skew-Hermitian matrix `Mᴴ = -M`, `star v ⬝ᵥ (M *ᵥ v)` is skew-adjoint. -/
theorem star_dotProduct_mulVec_self_of_skewHermitian {n R : Type*} [Fintype n] [Ring R]
    [StarRing R] {M : Matrix n n R} (hM : Mᴴ = -M) (v : n → R) :
    star (star v ⬝ᵥ (M *ᵥ v)) = -(star v ⬝ᵥ (M *ᵥ v)) := by
  rw [star_dotProduct_mulVec_self, hM, neg_mulVec, dotProduct_neg]

/-- For a skew-Hermitian matrix `Mᴴ = -M` over a ring with trivial star and torsion-free
addition, the quadratic form `v ⬝ᵥ (M *ᵥ v)` vanishes. -/
theorem dotProduct_mulVec_self_eq_zero_of_skewHermitian {n R : Type*} [Fintype n] [Ring R]
    [StarRing R] [TrivialStar R] [IsAddTorsionFree R] {M : Matrix n n R} (hM : Mᴴ = -M)
    (v : n → R) : v ⬝ᵥ (M *ᵥ v) = 0 := by
  have h := star_dotProduct_mulVec_self_of_skewHermitian hM v
  have hv : star v = v := funext fun _ ↦ star_trivial _
  rw [hv, star_trivial, eq_neg_iff_add_eq_zero, ← two_nsmul] at h
  exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide) (AddCommute.all _ _)
    (h.trans (nsmul_zero 2).symm)

end Matrix
