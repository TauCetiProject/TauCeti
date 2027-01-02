/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Opposite

/-!
# The involution of `K₁` of a ring with involution

For a ring with involution `R`, conjugate transposition `A ↦ Aᴴ` reverses products of invertible
matrices. Since algebraic `K₁` is abelian, `[A] ↦ [Aᴴ]` is an involution of the group `K₁(R)`. It
is the transpose into the opposite ring, followed by the ring isomorphism `Rᵐᵒᵖ ≃+* R` given by
the involution of `R`.

## Main definitions

* `TauCeti.AlgebraicK1.instStarMul`: the involution `[A] ↦ [Aᴴ]` of `K₁(R)`.

## Main results

* `TauCeti.AlgebraicK1.star_eq_map_transposeOp`: transpose followed by the ring involution.
* `TauCeti.AlgebraicK1.star_mk`, `TauCeti.AlgebraicK1.star_ofUnits`: the values on classes of
  invertible matrices and of units.
* `TauCeti.AlgebraicK1.map_star_of_twist`: compatibility with an involution up to a twist.
* `TauCeti.AlgebraicK1.star_map`: a homomorphism of rings with involution commutes with the
  involutions of `K₁`.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), 358–426, §6.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.AlgebraicK1

variable {R S : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S]

private theorem map_transposeOp_mk (n : ℕ) (u : GL (Fin n) R) :
    map ((starRingEquiv : R ≃+* Rᵐᵒᵖ).symm : Rᵐᵒᵖ →+* R) (transposeOp (mk R n u)) =
      mk R n (star u) := by
  rw [transposeOp_mk, map_mk]
  refine congrArg _ (Units.ext ?_)
  ext i j
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_coe,
    RingHom.mapMatrix_apply, Matrix.map_apply, coe_unop_transposeOpEquiv, Units.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  exact (RingEquiv.symm_apply_eq _).2 (by simp)

/-- The involution `[A] ↦ [Aᴴ]` of `K₁` of a ring with involution. -/
instance instStarMul : StarMul (AlgebraicK1 R) where
  star x := map ((starRingEquiv : R ≃+* Rᵐᵒᵖ).symm : Rᵐᵒᵖ →+* R) (transposeOp x)
  star_involutive x := by
    obtain ⟨n, u, rfl⟩ := exists_mk x
    simp only [map_transposeOp_mk, star_star]
  star_mul x y := by simp only [map_mul, mul_comm]

/-- The involution on `K₁(R)` is transposition to the opposite ring followed by the map
induced by the ring involution. -/
theorem star_eq_map_transposeOp (x : AlgebraicK1 R) :
    star x = map ((starRingEquiv : R ≃+* Rᵐᵒᵖ).symm : Rᵐᵒᵖ →+* R) (transposeOp x) :=
  (rfl)

/-- The involution of `K₁(R)` sends the class of an invertible matrix to the class of its
conjugate transpose. -/
@[simp]
theorem star_mk (n : ℕ) (u : GL (Fin n) R) : star (mk R n u) = mk R n (star u) :=
  map_transposeOp_mk n u

/-- The involution of `K₁(R)` sends the class of a unit `u` to the class of `u⋆`. -/
@[simp]
theorem star_ofUnits (u : Rˣ) : star (ofUnits R u) = ofUnits R (star u) := by
  rw [ofUnits_apply, ofUnits_apply, star_mk]
  refine congrArg _ (Units.ext ?_)
  ext i j
  obtain rfl := Subsingleton.elim j i
  simp

/-- A ring homomorphism intertwining the involutions up to an endomorphism `τ` induces
a homomorphism of K₁ groups intertwining their involutions up to `map τ`. -/
theorem map_star_of_twist (f : R →+* S) (τ : S →+* S)
    (h : ∀ a, f (star a) = τ (star (f a))) (x : AlgebraicK1 R) :
    map f (star x) = map τ (star (map f x)) := by
  obtain ⟨n, u, rfl⟩ := exists_mk x
  simp only [star_mk, map_mk]
  refine congrArg _ (Units.ext ?_)
  ext i j
  simp [Matrix.star_eq_conjTranspose, h]

/-- A homomorphism of rings with involution commutes with the involutions of `K₁`. -/
@[simp]
theorem star_map {F : Type*} [FunLike F R S] [RingHomClass F R S] [StarHomClass F R S] (f : F)
    (x : AlgebraicK1 R) : star (map (f : R →+* S) x) = map (f : R →+* S) (star x) := by
  simpa only [map_id, MonoidHom.id_apply] using
    (map_star_of_twist (f : R →+* S) (RingHom.id S) (fun a ↦ map_star f a) x).symm

end TauCeti.AlgebraicK1
