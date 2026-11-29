/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Star.Basic

/-!
# Conjugating the entries of a matrix

Over a commutative star ring, conjugating the entries of a matrix is mapping it through the ring
homomorphism `starRingEnd`, so lemmas about ring homomorphisms apply to it. The entries of an
integral matrix are fixed by conjugation, so over any star ring its conjugate transpose is its
transpose. Over any star semiring, a matrix `x` pulling the sesquilinear form of Gram matrix `A`
back to that of `B` (`star x * A * x = B`) carries pairings for `B` to pairings for `A`.

## Main results

* `Matrix.map_star_eq_map_starRingEnd`: `M.map star = M.map (starRingEnd α)`.
* `Matrix.conjTranspose_map_mul_mul`: a star-preserving ring map preserves matrix pairings.
* `Matrix.transpose_map_starRingEnd`: `(M.map (starRingEnd α))ᵀ = Mᴴ`.
* `Matrix.conjTranspose_map_intCast`: an integral matrix, viewed as a matrix over a star ring
  such as `ℂ`, has `Xᴴ = Xᵀ`.
* `Matrix.conjTranspose_zero_of_starMul` and `Matrix.conjTranspose_smul_one_of_starMul`:
  conjugate transpose fixes zero and conjugates scalar matrices using
  `TauCeti.star_zero_of_starMul`.
* `Matrix.conjTranspose_mul_mul_mul_of_star_mul_mul_eq`: if `star x * A * x = B`, then
  `(x F)ᴴ A (x F') = Fᴴ B F'`.
* `Matrix.conjTranspose_inv_mul_mul_mul_inv_mul`: for invertible `x` with `star x * A * x = B`,
  `(x⁻¹ F)ᴴ B (x⁻¹ G) = Fᴴ A G`.
* `Matrix.star_dotProduct_mulVec_self_of_conjTranspose_eq_neg`,
  `Matrix.dotProduct_mulVec_self_eq_zero_of_conjTranspose_eq_neg`: quadratic forms of skew-Hermitian
  matrices are skew-adjoint, and vanish when `star` is trivial and addition is torsion-free.
-/

public section

open scoped Matrix

namespace Matrix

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

/-- A ring homomorphism commuting with star preserves matrix pairings, applying it to the
form and both families of vectors. -/
theorem conjTranspose_map_mul_mul {n q r R S : Type*} [Fintype n] [NonAssocSemiring R]
    [StarRing R] [NonAssocSemiring S] [StarRing S] {f : R →+* S}
    (hf : ∀ a, f (star a) = star (f a)) (A : Matrix n n R)
    (F : Matrix n q R) (G : Matrix n r R) :
    (F.map f)ᴴ * A.map f * G.map f = (Fᴴ * A * G).map f := by
  rw [← conjTranspose_map f hf, ← Matrix.map_mul, ← Matrix.map_mul]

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

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] {A : Matrix n n R}

/-- Pulling both families of vectors back by an invertible frame changes their pairing
from the pulled-back form `B` to the original form `A`. -/
theorem conjTranspose_inv_mul_mul_mul_inv_mul {q r : Type*} {B : Matrix n n R} {x : GL n R}
    (hx : star (x : Matrix n n R) * A * x = B) (F : Matrix n q R) (G : Matrix n r R) :
    ((x : Matrix n n R)⁻¹ * F)ᴴ * B * ((x : Matrix n n R)⁻¹ * G) = Fᴴ * A * G := by
  rw [← conjTranspose_mul_mul_mul_of_star_mul_mul_eq hx]
  simp only [mul_nonsing_inv_cancel_left _ _ (isUnits_det_units x)]

end CommRing

/-- Over a star semiring, conjugating `star v ⬝ᵥ (M *ᵥ v)` replaces `M` by `Mᴴ`. -/
theorem star_dotProduct_mulVec_self {n R : Type*} [Fintype n] [NonUnitalSemiring R] [StarRing R]
    (M : Matrix n n R) (v : n → R) :
    star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (Mᴴ *ᵥ v) := by
  rw [← star_dotProduct, star_mulVec, dotProduct_mulVec]

/-- For a skew-Hermitian matrix `Mᴴ = -M`, `star v ⬝ᵥ (M *ᵥ v)` is skew-adjoint. -/
theorem star_dotProduct_mulVec_self_of_conjTranspose_eq_neg {n R : Type*} [Fintype n] [Ring R]
    [StarRing R] {M : Matrix n n R} (hM : Mᴴ = -M) (v : n → R) :
    star (star v ⬝ᵥ (M *ᵥ v)) = -(star v ⬝ᵥ (M *ᵥ v)) := by
  rw [star_dotProduct_mulVec_self, hM, neg_mulVec, dotProduct_neg]

/-- For a skew-Hermitian matrix `Mᴴ = -M` over a ring with trivial star and torsion-free
addition, the quadratic form `v ⬝ᵥ (M *ᵥ v)` vanishes. -/
theorem dotProduct_mulVec_self_eq_zero_of_conjTranspose_eq_neg {n R : Type*} [Fintype n] [Ring R]
    [StarRing R] [TrivialStar R] [IsAddTorsionFree R] {M : Matrix n n R} (hM : Mᴴ = -M)
    (v : n → R) : v ⬝ᵥ (M *ᵥ v) = 0 := by
  have h := star_dotProduct_mulVec_self_of_conjTranspose_eq_neg hM v
  have hv : star v = v := funext fun _ ↦ star_trivial _
  rw [hv, star_trivial, eq_neg_iff_add_eq_zero, ← two_nsmul] at h
  exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide) (AddCommute.all _ _)
    (h.trans (nsmul_zero 2).symm)

end Matrix
