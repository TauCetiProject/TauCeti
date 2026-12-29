/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.Associativity.Basic

/-!
# Ordinary consumers of relative balanced associativity

These examples exercise the comparison on objects and maps when the two iterated universal
properties use the same representing category. This is the formal regular-middle boundary case:
both representations are the identity, so the comparison computes to the identity while retaining
the unit, counit, naturality, and triangle equations used by a genuine regular bimodule.
-/

public section

namespace TauCeti.RelativeBalancedTensor.RegularConsumer

open CategoryTheory

universe v u

variable {Q : Type u} [Category.{v} Q]

abbrev regularRepresentation : Q ≌ Q := CategoryTheory.Equivalence.refl

/-- In the regular-middle boundary case the associativity functor fixes objects. -/
theorem regular_obj (X : Q) :
    (associativityFunctor regularRepresentation regularRepresentation).obj X = X := by
  rfl

/-- In the regular-middle boundary case the associativity functor fixes balanced maps. -/
theorem regular_map {X Y : Q} (f : X ⟶ Y) :
    (associativityFunctor regularRepresentation regularRepresentation).map f = f := by
  simp [associativityFunctor, associativityEquivalence]

/-- The elementary comparison is the identity in the regular-middle boundary case. -/
theorem regular_comparison (X : Q) :
    (associativityComparison regularRepresentation regularRepresentation).hom.app X = 𝟙 X := by
  simp [associativityComparison, associativityFunctor, associativityEquivalence]

/-- The consistency triangle specializes to the ordinary identity coherence. -/
theorem regular_triangle (X : Q) :
    (associativityFunctor regularRepresentation regularRepresentation).map
          ((associativityUnit regularRepresentation regularRepresentation).hom.app X) ≫
        (associativityCounit regularRepresentation regularRepresentation).hom.app
          ((associativityFunctor regularRepresentation regularRepresentation).obj X) =
      𝟙 ((associativityFunctor regularRepresentation regularRepresentation).obj X) :=
  associativity_triangle regularRepresentation regularRepresentation X

/-- The comparison square on an arbitrary elementary map is the ordinary identity square. -/
theorem regular_map_square {X Y : Q} (f : X ⟶ Y) :
    (associativityFunctor regularRepresentation regularRepresentation ⋙ 𝟭 Q).map f ≫
        (associativityComparison regularRepresentation regularRepresentation).hom.app Y =
      (associativityComparison regularRepresentation regularRepresentation).hom.app X ≫ f := by
  exact associativityComparison_naturality regularRepresentation regularRepresentation f

end TauCeti.RelativeBalancedTensor.RegularConsumer

