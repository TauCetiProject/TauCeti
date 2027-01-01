/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

/-!
# Morphisms of stacks of pure relative dimension

A morphism of stacks in groupoids has pure relative dimension `d` if it is representable by
algebraic spaces and its base changes to schemes are representable by schemes with pure relative
dimension `d`. This is the representable property induced by
`MorphismProperty.presheaf (@PureRelativeDimension d)`.

The property is stable under 2-base change. Both projections of a 2-fibre product inherit the
pure relative dimension of the morphism being base changed.

This API supports the stack dimension and quotient dimension targets in
`TauCetiRoadmap/VirtualFundamentalClass/README.md`, Sections 0.2 and 0.3.

The stack morphism predicate and its 2-fibre product base-change statements adapt the corresponding
prerequisite in `GromovWitten/AlgebraicGeometry/Stacks/Dimension.lean` at source commit
`f27f369076556f42df6f09bb02cdd802fc0bfa2f`.
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

variable {X Y Z : StackInGroupoids.{u}}

namespace Hom

/-- A morphism of stacks in groupoids has pure relative dimension `d` if it is representable by
algebraic spaces and its base changes to schemes have pure relative dimension `d`. -/
def HasPureRelativeDimension (f : Hom X Y) (d : ℕ) : Prop :=
  RepresentableProperty (MorphismProperty.presheaf (@PureRelativeDimension.{u} d)) f

/-- Unfolds `HasPureRelativeDimension` as the representable property of scheme morphisms of pure
relative dimension `d`. -/
theorem hasPureRelativeDimension_iff_representableProperty (f : Hom X Y) (d : ℕ) :
    f.HasPureRelativeDimension d ↔
      RepresentableProperty (MorphismProperty.presheaf (@PureRelativeDimension.{u} d)) f :=
  Iff.rfl

end Hom

namespace twoFiberProduct

variable (f : Hom X Z) (g : Hom Y Z) (d : ℕ)

/-- The second projection of a 2-fibre product inherits the pure relative dimension of its first
map. -/
theorem hasPureRelativeDimension_snd (hf : f.HasPureRelativeDimension d) :
    Hom.HasPureRelativeDimension (X := twoFiberProduct f g)
      (Stack.twoFiberProduct.snd.{u + 1, u} f g) d :=
  RepresentableProperty.baseChange_snd hf g

/-- The first projection of a 2-fibre product inherits the pure relative dimension of its second
map. -/
theorem hasPureRelativeDimension_fst (hg : g.HasPureRelativeDimension d) :
    Hom.HasPureRelativeDimension (X := twoFiberProduct f g)
      (Stack.twoFiberProduct.fst.{u + 1, u} f g) d :=
  RepresentableProperty.baseChange hg f

end twoFiberProduct

end TauCeti.AlgebraicGeometry.StackInGroupoids
