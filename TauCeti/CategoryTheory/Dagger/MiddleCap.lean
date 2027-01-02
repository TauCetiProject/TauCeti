/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Standard
public import TauCeti.CategoryTheory.Monoidal.Rigid.MiddleCap

/-!
# The dagger of a middle cup or cap

In a dagger monoidal category, an exact pairing `P` of `X` with `Y` has a dagger pairing of `Y` with
`X` (`CategoryTheory.ExactPairing.dagger`). The dagger of the middle cap of `P` is the middle cup of
the dagger pairing (`CategoryTheory.ExactPairing.dagger_capMid`), and the dagger of the middle cup
is the middle cap (`CategoryTheory.ExactPairing.dagger_cupMid`).
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C] {X Y : C}

/-- The dagger of the middle cap of a pairing is the middle cup of the dagger pairing. Not a `simp`
lemma: where a pairing of `Y` with `X` is given, the middle cup of that one is preferred. -/
theorem dagger_capMid (P : ExactPairing X Y) (A B : C) :
    dagger (capMid X Y A B) = @cupMid C _ _ Y X A B P.dagger := by
  simp only [capMid_def, cupMid_def, dagger_coevaluation, dagger_comp, dagger_whiskerLeft,
    dagger_whiskerRight, dagger_associator_hom, dagger_associator_inv, dagger_leftUnitor_hom,
    Category.assoc]

/-- The dagger of the middle cup of a pairing is the middle cap of the dagger pairing. Not a `simp`
lemma, for the same reason as `dagger_capMid`. -/
theorem dagger_cupMid (P : ExactPairing X Y) (A B : C) :
    dagger (cupMid X Y A B) = @capMid C _ _ Y X A B P.dagger := by
  simp only [capMid_def, cupMid_def, dagger_evaluation, dagger_comp, dagger_whiskerLeft,
    dagger_whiskerRight, dagger_associator_hom, dagger_associator_inv, dagger_leftUnitor_inv,
    Category.assoc]

end CategoryTheory.ExactPairing
