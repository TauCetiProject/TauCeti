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

/-- Replacing the inverse using `ε` recovers `ε` as the counit isomorphism. -/
@[simp]
lemma changeInverse_compInverseIso_counitIso
    {A B : Type*} [Category* A] [Category* B] (e : A ≌ B) (L : B ⥤ A)
    (ε : L ⋙ e.functor ≅ 𝟭 B) :
    (e.changeInverse (Iso.compInverseIso (H := e) (G := L) ε.symm)).counitIso = ε := by
  ext Y
  simp [Equivalence.changeInverse, Iso.compInverseIso]

end CategoryTheory.Equivalence
