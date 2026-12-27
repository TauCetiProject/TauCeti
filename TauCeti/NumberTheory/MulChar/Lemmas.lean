/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The zero extension of a unit character

`MulChar.ofUnitHom` extends a unit homomorphism `χ : Rˣ →* R'ˣ` by zero to a multiplicative
character. It carries the inverse of `χ` to the inverse character, and for values in an
`RCLike` field, where the values of `χ` on a finite unit group have norm one and so their
inverses are their conjugates, to the conjugate character. It also carries integer powers to
integer powers, and pulling homomorphisms back along a surjection onto their domain before
extending by zero is injective.

Restricting a character to a submonoid, `MulChar.domRestrict`, is such a zero extension; it
commutes with inversion, restricting to the top subring changes no values, and at the
determinant of an invertible matrix over a subring the restriction is the character at the
determinant over the ring.

## Main results

* `MulChar.ofUnitHom_inv`: `ofUnitHom χ⁻¹ = (ofUnitHom χ)⁻¹`.
* `MulChar.ofUnitHom_inv_eq_star`: for `RCLike` values, `ofUnitHom χ⁻¹ = star (ofUnitHom χ)`.
* `MulChar.ofUnitHom_zpow`: `ofUnitHom (χ ^ n) = ofUnitHom χ ^ n`.
* `MulChar.star_apply_eq_pow_orderOf_sub_one`: for a nontrivial complex character `χ` of order
  `d`, `conj (χ y) = χ y ^ (d - 1)`.
* `MulChar.ofUnitHom_comp_injective`: for a surjection `f : Rˣ →* G`, the map
  `χ ↦ ofUnitHom (χ.comp f)` is injective.
* `MulChar.domRestrict_inv`: `(χ.domRestrict T)⁻¹ = χ⁻¹.domRestrict T`.
* `MulChar.domRestrict_top_apply`: `χ.domRestrict ⊤ x = χ x`.
* `MulChar.domRestrict_apply_det`: the restriction of `χ` to a subring `O`, at the determinant
  of an invertible matrix over `O`, is `χ` at the determinant of the matrix over the ring.
-/

public section

namespace MulChar

/-- The zero extension of the inverse of a unit homomorphism is the inverse character. -/
theorem ofUnitHom_inv {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R'] (χ : Rˣ →* R'ˣ) :
    ofUnitHom χ⁻¹ = (ofUnitHom χ)⁻¹ := by
  simpa [ofUnitHom_eq] using map_inv (mulEquivToUnitHom (R := R) (R' := R')).symm χ

/-- The zero extension of an integer power of a unit homomorphism is that power of the zero
extension. -/
theorem ofUnitHom_zpow {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R'] (χ : Rˣ →* R'ˣ)
    (n : ℤ) : ofUnitHom (χ ^ n) = ofUnitHom χ ^ n := by
  simpa [ofUnitHom_eq] using map_zpow (mulEquivToUnitHom (R := R) (R' := R')).symm χ n

/-- Pulling unit homomorphisms back along a surjection onto `G` and extending by zero gives
different characters for different homomorphisms on `G`. -/
theorem ofUnitHom_comp_injective {R R' G : Type*} [CommMonoid R] [CommMonoidWithZero R']
    [MulOneClass G] {f : Rˣ →* G} (hf : Function.Surjective f) :
    Function.Injective fun χ : G →* R'ˣ ↦ ofUnitHom (χ.comp f) := fun a b hab ↦
  (MonoidHom.cancel_right hf).mp <| equivToUnitHom.symm.injective <| by
    simpa only [ofUnitHom_eq] using hab

/-- For a unit homomorphism `χ` with values in an `RCLike` field `K` on a ring with finitely
many units, the zero extension of `χ⁻¹` is the conjugate of the zero extension of `χ`. -/
theorem ofUnitHom_inv_eq_star {R K : Type*} [CommRing R] [Finite Rˣ] [RCLike K]
    (χ : Rˣ →* Kˣ) : ofUnitHom χ⁻¹ = star (ofUnitHom χ) := by
  ext a
  simpa using RCLike.inv_eq_conj
    (((Units.coeHom K).comp χ).isOfFinOrder (isOfFinOrder_of_finite a)).norm_eq_one

/-- For a nontrivial complex multiplicative character `χ` of order `d` on a commutative ring with
finitely many units, `conj (χ y) = χ y ^ (d - 1)`. -/
theorem star_apply_eq_pow_orderOf_sub_one {R : Type*} [CommRing R] [Finite Rˣ]
    {χ : MulChar R ℂ} (hχ : χ ≠ 1) (y : R) : star (χ y) = χ y ^ (orderOf χ - 1) := by
  have hd : orderOf χ ≠ 1 := mt orderOf_eq_one_iff.mp hχ
  have hinv : χ⁻¹ = χ ^ (orderOf χ - 1) := inv_eq_of_mul_eq_one_right <| by
    rw [← pow_succ', Nat.sub_add_cancel χ.orderOf_pos, pow_orderOf_eq_one]
  rw [star_apply', hinv, pow_apply' χ (by have := χ.orderOf_pos; omega)]

/-- Restricting a character to a submonoid commutes with inversion. -/
@[simp]
theorem domRestrict_inv {R R' S : Type*} [CommMonoid R] [CommMonoidWithZero R'] [SetLike S R]
    [SubmonoidClass S R] (T : S) (χ : MulChar R R') :
    (χ.domRestrict T)⁻¹ = χ⁻¹.domRestrict T :=
  (map_inv (domRestrictHom T R') χ).symm

/-- Restricting a character of a ring to the top subring does not change its values. -/
theorem domRestrict_top_apply {A R' : Type*} [CommRing A] [CommMonoidWithZero R']
    (χ : MulChar A R') (x : (⊤ : Subring A)) : χ.domRestrict ⊤ x = χ x := by
  rw [domRestrict_apply]
  split_ifs with h
  · rfl
  · exact (χ.map_nonunit fun h' ↦ h ((isUnit_map_iff Subring.topEquiv x).mp h')).symm

/-- The restriction of a character to a subring, at the determinant of an invertible matrix over
the subring, is the character at the determinant of the matrix seen over the ambient ring. -/
theorem domRestrict_apply_det {A C n : Type*} [CommRing A] [CommMonoidWithZero C] [Fintype n]
    [DecidableEq n] {O : Subring A} (φ : MulChar A C) (k : Matrix.GeneralLinearGroup n O) :
    φ.domRestrict O k.val.det = φ ↑(Matrix.GeneralLinearGroup.map O.subtype k).det := by
  rw [Matrix.GeneralLinearGroup.val_det_map, domRestrict_apply,
    ite_eq_left (Matrix.GeneralLinearGroup.val_det_apply k ▸ k.det.isUnit),
    Matrix.GeneralLinearGroup.val_det_apply, Subring.coe_subtype]

end MulChar
