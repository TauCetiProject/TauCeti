/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.CommSq

/-!
# Commutative squares from lattice functors

For a functor `Q : P ⥤ 𝒜` from a lattice `P` into an arbitrary category `𝒜`, the binary
intersection-union square `(A ⊓ B, A, B, A ⊔ B)` commutes
(`CategoryTheory.Functor.commSq_map_homOfLE_inf_sup`).
-/

public section

namespace CategoryTheory.Functor

/-- The commutative square `Q(A ⊓ B) → Q(A), Q(B) → Q(A ⊔ B)` induced by a functor `Q : P ⥤ 𝒜`
from a lattice `P`. -/
theorem commSq_map_homOfLE_inf_sup {P : Type*} [Lattice P] {𝒜 : Type*} [Category* 𝒜]
    (Q : P ⥤ 𝒜) (A B : P) :
    CommSq (Q.map (homOfLE (inf_le_left : A ⊓ B ≤ A)))
      (Q.map (homOfLE (inf_le_right : A ⊓ B ≤ B)))
      (Q.map (homOfLE (le_sup_left : A ≤ A ⊔ B)))
      (Q.map (homOfLE (le_sup_right : B ≤ A ⊔ B))) :=
  ⟨by rw [← Q.map_comp, ← Q.map_comp, homOfLE_comp, homOfLE_comp]⟩

end CategoryTheory.Functor
