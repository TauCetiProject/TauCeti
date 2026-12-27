/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Representable.Comp

/-!
# Checks for composites of morphisms representable by algebraic spaces

The composite of a morphism representable by algebraic spaces with an identity, on either side,
is representable by algebraic spaces, and so is the composite of two morphisms of schemes. A
pseudofunctor with a morphism of schemes to a scheme, here the stack of a scheme, is representable
by an algebraic space, and the discrete pseudofunctor of the functor of points of a scheme is
representable by an algebraic space.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.AlgebraicGeometry.RepresentableCompExample

open StackInGroupoids

/-- The composite with an identity on the right. -/
example {X Y : SchPseudofunctor.{u}} {f : X ⟶ Y} (hf : IsRepresentableBySpaces f) :
    IsRepresentableBySpaces (f ≫ 𝟙 Y) :=
  hf.comp (.id Y)

/-- The composite with an identity on the left. -/
example {X Y : SchPseudofunctor.{u}} {f : X ⟶ Y} (hf : IsRepresentableBySpaces f) :
    IsRepresentableBySpaces (𝟙 X ≫ f) :=
  (IsRepresentableBySpaces.id X).comp hf

/-- The composite of two morphisms of schemes. -/
example {X Y Z : Scheme.{u}}
    (f : (ofScheme X).toSchPseudofunctor ⟶ (ofScheme Y).toSchPseudofunctor)
    (g : (ofScheme Y).toSchPseudofunctor ⟶ (ofScheme Z).toSchPseudofunctor) :
    IsRepresentableBySpaces (f ≫ g) :=
  (IsRepresentableBySpaces.ofScheme f).comp (.ofScheme g)

/-- The source of a morphism of schemes is representable by an algebraic space because the target
is. -/
example {X Y : Scheme.{u}}
    (f : (ofScheme X).toSchPseudofunctor ⟶ (ofScheme Y).toSchPseudofunctor) :
    IsRepresentableBySpace (ofScheme X).toSchPseudofunctor :=
  (IsRepresentableBySpaces.ofScheme f).isRepresentableBySpace (isRepresentableBySpace_ofScheme Y)

/-- The discrete pseudofunctor of the functor of points of a scheme is representable by an
algebraic space. -/
example (X : Scheme.{u}) :
    IsRepresentableBySpace (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X)) :=
  (isRepresentableBySpace_ofPresheaf_iff _).2 (Spaces.IsAlgebraicSpace.yoneda_obj X)

end TauCeti.AlgebraicGeometry.RepresentableCompExample
