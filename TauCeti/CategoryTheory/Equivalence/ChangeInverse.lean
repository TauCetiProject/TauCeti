/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-!
# Counit after changing the inverse of an equivalence

A natural isomorphism `ε : L ⋙ e.functor ≅ 𝟭 B` identifies `L` with the inverse of `e`.
Changing the inverse along this identification recovers `ε` as the counit.
-/

public section

namespace CategoryTheory.Equivalence

/-- The counit at `Y` after replacing the inverse using `ε` is the given component at `Y`. -/
@[simp]
lemma changeInverse_compInverseIso_counitIso_app
    {A B : Type*} [Category* A] [Category* B] (e : A ≌ B) (L : B ⥤ A)
    (ε : L ⋙ e.functor ≅ 𝟭 B) (Y : B) :
    (e.changeInverse (Iso.compInverseIso (H := e) (G := L) ε.symm)).counitIso.app Y =
      ε.app Y := by
  apply Iso.ext
  simp [Equivalence.changeInverse, Iso.compInverseIso]

end CategoryTheory.Equivalence
