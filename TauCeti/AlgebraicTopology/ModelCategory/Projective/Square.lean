/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Arrow

/-!
# The projective model structure on commutative squares

A commutative square is an object of `Arrow (Arrow C)`. Iterating the projective arrow construction
therefore gives the projective model structure on commutative squares, with levelwise weak
equivalences and fibrations at all four vertices.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

/-- The category of commutative squares in `C`. -/
abbrev CommutativeSquare (C : Type u) [Category.{v} C] := Arrow (Arrow C)

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- The projective model structure on commutative squares, obtained by iterating the arrow
construction. -/
@[instance_reducible]
def ModelCategory.square : ModelCategory (CommutativeSquare C) := inferInstance

lemma weakEquivalence_square_iff {S T : CommutativeSquare C} (φ : S ⟶ T) :
    WeakEquivalence φ ↔
      (WeakEquivalence φ.left.left ∧ WeakEquivalence φ.left.right) ∧
      (WeakEquivalence φ.right.left ∧ WeakEquivalence φ.right.right) := by
  rw [weakEquivalence_arrow_iff, weakEquivalence_arrow_iff φ.left,
    weakEquivalence_arrow_iff φ.right]

lemma fibration_square_iff {S T : CommutativeSquare C} (φ : S ⟶ T) :
    Fibration φ ↔
      (Fibration φ.left.left ∧ Fibration φ.left.right) ∧
      (Fibration φ.right.left ∧ Fibration φ.right.right) := by
  rw [fibration_arrow_iff, fibration_arrow_iff φ.left, fibration_arrow_iff φ.right]

end HomotopicalAlgebra.Projective
