/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Monoid homomorphisms of a slice category on underlying morphisms

Let `G` and `H` be monoid objects of `Over S`, for the cartesian monoidal structure given by
pullbacks. A monoid homomorphism `φ : G ⟶ H` (`IsMonHom φ`) is compatible with the units and the
multiplications. This file states these compatibilities for the underlying morphism `φ.left`: it
carries the unit section of `G` to that of `H` (`CategoryTheory.Over.one_hom_left`), and the
multiplication `G ×_S G ⟶ G` of `G` to that of `H` (`CategoryTheory.Over.mul_hom_left`). For group
schemes over `S`, these say that a homomorphism preserves the identity section and the group law.
-/

public section

open CategoryTheory Limits MonoidalCategory MonObj

attribute [local instance] Over.cartesianMonoidalCategory

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] [HasPullbacks C] {S : C} {G H : Over S} [MonObj G] [MonObj H]
  (φ : G ⟶ H) [IsMonHom φ]

/-- A monoid homomorphism of `Over S` carries the unit section of its source to that of its
target. -/
@[reassoc (attr := simp)]
theorem one_hom_left : η[G].left ≫ φ.left = η[H].left := by
  rw [← Over.comp_left, IsMonHom.one_hom]

/-- A monoid homomorphism of `Over S` carries the multiplication `G ×_S G ⟶ G` of its source to
that of its target. -/
@[reassoc]
theorem mul_hom_left :
    μ[G].left ≫ φ.left =
      pullback.map _ _ _ _ φ.left φ.left (𝟙 S) (by simp) (by simp) ≫ μ[H].left := by
  rw [← Over.comp_left, IsMonHom.mul_hom, Over.comp_left, Over.tensorHom_left]

end CategoryTheory.Over
