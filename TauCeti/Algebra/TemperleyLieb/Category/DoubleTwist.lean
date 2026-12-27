/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.ParityTwist
public import TauCeti.CategoryTheory.Monoidal.DoubleTwist

/-!
# Twisting the Temperley–Lieb category twice by the parity

The twist `TauCeti.TLCat.parityTwist R δ` multiplies the associator of the Temperley–Lieb category
by the sign `(-1) ^ (a * b * c)`. The parity involution of the identity functor is a monoidal
involution of the twisted category too, and the inverse twist multiplies the associator by the same
sign. So twisting twice by this sign gives back the Temperley–Lieb category, over every commutative
ring (`TauCeti.TLCat.parityTwist_inverse_instMonoidalCategory`). If `2` is invertible, then the
second twist is the one by the parity involution of the twisted category
(`TauCeti.TLCat.ofInvolution_twistedParity`).

## Main declarations

* `TauCeti.TLCat.twistedParity`: the parity involution of the twisted category.
* `TauCeti.TLCat.parityTwist_inverse_app_hom`, `TauCeti.TLCat.parityTwist_inverse_app_inv`: the
  inverse twist is given by the same sign.
* `TauCeti.TLCat.parityTwist_inverse_instMonoidalCategory`: twisting twice gives back the monoidal
  structure of the Temperley–Lieb category.
* `TauCeti.TLCat.ofInvolution_twistedParity`: the inverse twist is the twist by the parity
  involution, for `2` invertible.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R}

variable (R δ) in
/-- The parity involution of the identity functor of the parity twist: it is `(-1) ^ n` on `of n`.
-/
abbrev twistedParity : 𝟭 (parityTwist R δ).Twisted ⟶ 𝟭 (parityTwist R δ).Twisted :=
  (parityTwist R δ).twistedEnd (parity R δ)

/-- The square of the parity involution of the twist is the identity. -/
@[simp]
theorem twistedParity_comp_twistedParity : twistedParity R δ ≫ twistedParity R δ = 𝟙 _ :=
  (parityTwist R δ).twistedEnd_comp_self parity_comp_parity

/-- **The inverse of the parity twist is given by the same sign.** -/
theorem parityTwist_inverse_app_hom (X Y Z : TLCat R δ) :
    ((parityTwist R δ).inverse.app X Y Z).hom =
      (((-1) ^ (X.as * Y.as * Z.as) : ℤˣ) • 𝟙 (X ⊗ Y ⊗ Z) : X ⊗ Y ⊗ Z ⟶ X ⊗ Y ⊗ Z) :=
  ((parityTwist R δ).inverse_app_hom X Y Z).trans (parityTwist_app_inv X Y Z)

/-- The inverses of the automorphisms of the inverse of the parity twist are given by the same sign.
-/
theorem parityTwist_inverse_app_inv (X Y Z : TLCat R δ) :
    ((parityTwist R δ).inverse.app X Y Z).inv =
      (((-1) ^ (X.as * Y.as * Z.as) : ℤˣ) • 𝟙 (X ⊗ Y ⊗ Z) : X ⊗ Y ⊗ Z ⟶ X ⊗ Y ⊗ Z) :=
  ((parityTwist R δ).inverse_app_inv X Y Z).trans (parityTwist_app_hom X Y Z)

/-- **When `2` is invertible, the inverse of the parity twist is the twist by the parity
involution** of the twisted category. -/
theorem ofInvolution_twistedParity [Invertible (2 : R)] :
    AssociatorTwist.ofInvolution R (twistedParity R δ) twistedParity_comp_twistedParity =
      (parityTwist R δ).inverse := by
  have key (w : AssociatorTwist (TLCat R δ))
      (hw : w = AssociatorTwist.ofInvolution R (parity R δ) parity_comp_parity) :
      AssociatorTwist.ofInvolution R (w.twistedEnd (parity R δ))
        (w.twistedEnd_comp_self parity_comp_parity) = w.inverse := by
    subst hw
    exact AssociatorTwist.ofInvolution_twistedEnd R parity_comp_parity
  exact key _ (parityTwist_eq_ofInvolution R δ)

/-- **Twisting twice by the parity gives back the Temperley–Lieb category**: the monoidal structures
are equal, on the same category. -/
theorem parityTwist_inverse_instMonoidalCategory :
    ((parityTwist R δ).inverse.instMonoidalCategory : MonoidalCategory (TLCat R δ)) =
      (inferInstance : MonoidalCategory (TLCat R δ)) :=
  (parityTwist R δ).inverse_instMonoidalCategory

end TauCeti.TLCat
