/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Adjunction
public import TauCeti.CategoryTheory.Preadditive.Comma

/-!
# Additivity of the comma equivalence

Transposition across additive adjoints leaves both components of a morphism unchanged.
-/

public section

namespace CategoryTheory.Adjunction

variable {A B : Type*} [Category* A] [Category* B] {G : B ⥤ A} {F : A ⥤ B}
    [Preadditive A] [Preadditive B] [F.Additive] [G.Additive] (adj : G ⊣ F)

/-- Transposing structure maps preserves addition of squares. -/
instance commaEquivalence_functor_additive : adj.commaEquivalence.functor.Additive where
  map_add := by intros; ext <;> simp

end CategoryTheory.Adjunction
