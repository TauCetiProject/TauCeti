/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Ring equivalences in an isomorphism of arrows

An isomorphism of arrows in `CommRingCat` gives a commutative square of ring homomorphisms
whose vertical maps are ring equivalences. This form of the square is useful when transporting
ring-theoretic properties between isomorphic ring homomorphisms.
-/

public section

namespace CategoryTheory.Iso

/-- The ring equivalences underlying an isomorphism of arrows in `CommRingCat` commute with
the ring homomorphisms represented by those arrows. -/
theorem commRingCatIsoToRingEquiv_arrow_comm
    {A B A' B' : CommRingCat} {φ : A ⟶ B} {ψ : A' ⟶ B'}
    (e : Arrow.mk φ ≅ Arrow.mk ψ) :
    (Arrow.rightFunc.mapIso e).commRingCatIsoToRingEquiv.toRingHom.comp φ.hom =
      ψ.hom.comp (Arrow.leftFunc.mapIso e).commRingCatIsoToRingEquiv.toRingHom := by
  have hw := CommRingCat.hom_ext_iff.mp e.hom.w
  simp only [Arrow.mk_hom, CommRingCat.hom_comp] at hw
  simp only [RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom,
    Functor.mapIso_hom, Arrow.leftFunc_map, Arrow.rightFunc_map]
  exact hw.symm

end CategoryTheory.Iso
