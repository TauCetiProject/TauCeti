/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Quotient

/-!
# Characters of a dynamic parabolic and its Levi

Let `λ` be a cocharacter of an affine group scheme over a commutative ring, with dynamic
parabolic `P(λ)`, dynamic unipotent subgroup `U(λ)` and dynamic Levi `Z(λ)`. A character of a
group scheme is a group-like element of its coordinate Hopf algebra. Restriction identifies the
characters of `P(λ)` with those of `Z(λ)`, and the inverse is pullback along the limit morphism
`P(λ) → Z(λ)`. In particular every character of `P(λ)` is trivial on `U(λ)`.

The reason is that a character of `P(λ)` is unchanged by conjugation by `λ(t)`, and so by the
limit as `t` tends to zero.

## Main declarations

* `BialgHom.parabolicCharacterEquivLevi`: restriction as a multiplicative equivalence from the
  characters of `P(λ)` to those of `Z(λ)`.
* `BialgHom.mk_conjugationCoeff_zero_eq_val`: a character of `P(λ)` is unchanged by the limit, in
  terms of the constant coefficient of conjugation by `λ`.
* `BialgHom.mapGroupLike_quotientMapOfLe_unipotentDefiningHopfIdeal_eq_one`: every character of
  `P(λ)` is trivial on `U(λ)`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- Restricting a character of `P(λ)` to `Z(λ)` and pulling it back along the limit morphism
gives the character back. -/
@[simp↓]
theorem mapGroupLike_parabolicLimitToLeviCoordinateMap_quotientMapOfLe
    (χ : GroupLike R (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)) :
    (parabolicLimitToLeviCoordinateMap l).hom.mapGroupLike
      ((CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom.mapGroupLike χ) = χ := by
  apply GroupLike.ext
  rw [val_mapGroupLike, val_mapGroupLike, parabolicLimitToLeviCoordinateMap_quotientMapOfLe_apply]
  simp [LaurentPolynomial.C_apply]

/-- **A character of `P(λ)` is unchanged by the limit.** If the function `h` on the group restricts
to a character `χ` of `P(λ)`, then so does the constant coefficient of its conjugate by `λ`. -/
theorem mk_conjugationCoeff_zero_eq_val
    {χ : GroupLike R (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)} {h : H}
    (hh : Ideal.Quotient.mk (parabolicDefiningHopfIdeal l).toIdeal h = χ.val) :
    Ideal.Quotient.mk (parabolicDefiningHopfIdeal l).toIdeal (conjugationCoeff l 0 h) = χ.val := by
  have hχ := congrArg GroupLike.val
    (l.mapGroupLike_parabolicLimitToLeviCoordinateMap_quotientMapOfLe χ)
  rw [val_mapGroupLike, val_mapGroupLike, ← hh, ← Ideal.Quotient.mkₐ_eq_mk R,
    CommHopfAlgCat.quotientMapOfLe_mk] at hχ
  -- The limit morphism takes the class of `h` on `Z(λ)` to that of the constant coefficient.
  rw [← CommHopfAlgCat.mkQuotient_apply (_root_.CommHopfAlgCat.of R H),
    parabolicLimitToLeviCoordinateMap_mk, CommHopfAlgCat.mkQuotient_apply] at hχ
  rwa [conjugationCoeff_apply, ← hh]

/-- Pulling a character of `Z(λ)` back along the limit morphism and restricting it to `Z(λ)`
gives the character back. -/
@[simp↓]
theorem mapGroupLike_quotientMapOfLe_parabolicLimitToLeviCoordinateMap
    (χ : GroupLike R (H ⧸ (leviDefiningHopfIdeal l).toIdeal)) :
    (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom.mapGroupLike
        ((parabolicLimitToLeviCoordinateMap l).hom.mapGroupLike χ) = χ := by
  apply GroupLike.ext
  rw [val_mapGroupLike, val_mapGroupLike, quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply]

/-- **The characters of `P(λ)` are the characters of `Z(λ)`.** The equivalence restricts a
character to the Levi, and its inverse pulls a character back along the limit morphism. -/
noncomputable def parabolicCharacterEquivLevi :
    GroupLike R (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) ≃*
    GroupLike R (H ⧸ (leviDefiningHopfIdeal l).toIdeal) :=
  MonoidHom.toMulEquiv
    (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom.mapGroupLike
    (parabolicLimitToLeviCoordinateMap l).hom.mapGroupLike
    (MonoidHom.ext l.mapGroupLike_parabolicLimitToLeviCoordinateMap_quotientMapOfLe)
    (MonoidHom.ext l.mapGroupLike_quotientMapOfLe_parabolicLimitToLeviCoordinateMap)

/-- The equivalence restricts a character of `P(λ)` to `Z(λ)`. This is not a `simp` lemma, so that
`simp` can cancel the equivalence with its inverse. -/
theorem parabolicCharacterEquivLevi_apply
    (χ : GroupLike R (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)) :
    l.parabolicCharacterEquivLevi χ =
      (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom.mapGroupLike χ :=
  (rfl)

/-- The inverse equivalence pulls a character of `Z(λ)` back along the limit morphism. This is not
a `simp` lemma, so that `simp` can cancel the equivalence with its inverse. -/
theorem parabolicCharacterEquivLevi_symm_apply
    (χ : GroupLike R (H ⧸ (leviDefiningHopfIdeal l).toIdeal)) :
    l.parabolicCharacterEquivLevi.symm χ =
      (parabolicLimitToLeviCoordinateMap l).hom.mapGroupLike χ :=
  (rfl)

/-- **Every character of `P(λ)` is trivial on `U(λ)`.** -/
@[simp↓]
theorem mapGroupLike_quotientMapOfLe_unipotentDefiningHopfIdeal_eq_one
    (χ : GroupLike R (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)) :
    (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
      l.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal).hom.mapGroupLike χ = 1 := by
  obtain ⟨ψ, rfl⟩ := l.parabolicCharacterEquivLevi.symm.surjective χ
  apply GroupLike.ext
  rw [parabolicCharacterEquivLevi_symm_apply, val_mapGroupLike, val_mapGroupLike,
    quotientMapOfLe_unipotentDefiningHopfIdeal_parabolicLimitToLeviCoordinateMap_apply]
  simp

end BialgHom
