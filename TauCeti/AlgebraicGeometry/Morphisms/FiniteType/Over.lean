/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# The category of finite-type schemes over a base

A finite-type scheme over a base is a scheme with a quasi-compact morphism to the base that is
locally of finite type. The category inherits all morphisms over the base.
These morphisms are locally of finite type (`CategoryTheory.Over.locallyOfFiniteType_left`).

A morphism over the base between schemes over it is locally of finite type when its source is
(`AlgebraicGeometry.Scheme.Hom.locallyOfFiniteType_of_isOver`). Conversely, a locally finite-type
morphism to a scheme locally of finite type over the base gives its source such a structure
(`AlgebraicGeometry.Scheme.Hom.induced_over`).
-/

public section

universe u

open CategoryTheory

namespace TauCeti

open AlgebraicGeometry

/-- Locally finite-type, quasi-compact morphisms remain so after base change. This instance
lets the morphism-property pullback functor act on the finite-type over-category. -/
-- The generic intersection instance needs explicit property arguments at this boundary.
instance : MorphismProperty.IsStableUnderBaseChange
    (@LocallyOfFiniteType ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) :=
  .inf (P := @LocallyOfFiniteType) (Q := @QuasiCompact)

/-- Composites of locally finite-type, quasi-compact morphisms remain locally of finite type
and quasi-compact. -/
instance : MorphismProperty.IsStableUnderComposition
    (@LocallyOfFiniteType ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) :=
  .inf (P := @LocallyOfFiniteType) (Q := @QuasiCompact)

end TauCeti

/-- A morphism `f : X ⟶ Y` in the category of schemes over `S` is locally of finite type when `X`
is locally of finite type over `S`. -/
lemma CategoryTheory.Over.locallyOfFiniteType_left {S : AlgebraicGeometry.Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) [AlgebraicGeometry.LocallyOfFiniteType X.hom] :
    AlgebraicGeometry.LocallyOfFiniteType f.left := by
  have : AlgebraicGeometry.LocallyOfFiniteType (f.left ≫ Y.hom) := by
    rw [Over.w]
    infer_instance
  exact AlgebraicGeometry.locallyOfFiniteType_of_comp f.left Y.hom

namespace AlgebraicGeometry.Scheme

/-- The full subcategory of schemes over the base whose structure morphisms are of finite type. -/
protected abbrev FiniteType (S : Scheme.{u}) :=
  (@LocallyOfFiniteType ⊓ @QuasiCompact : MorphismProperty Scheme.{u}).Over ⊤ S

instance {S : Scheme.{u}} (X : S.FiniteType) : LocallyOfFiniteType X.hom := X.prop.1

instance {S : Scheme.{u}} (X : S.FiniteType) : QuasiCompact X.hom := X.prop.2

/-- Regard a locally finite-type, quasi-compact structure morphism as a finite-type scheme
over its target. -/
abbrev FiniteType.mk {S X : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    [QuasiCompact f] : S.FiniteType :=
  MorphismProperty.Over.mk ⊤ f ⟨inferInstance, inferInstance⟩

/-- A morphism `f : X ⟶ Y` over `S` is locally of finite type when `X` is locally of finite type
over `S`. -/
lemma Hom.locallyOfFiniteType_of_isOver {X Y : Scheme.{u}} (S : Scheme.{u}) [X.Over S]
    [Y.Over S] (f : X ⟶ Y) [f.IsOver S] [LocallyOfFiniteType (X ↘ S)] :
    LocallyOfFiniteType f := by
  have : LocallyOfFiniteType (f ≫ Y ↘ S) := by
    rw [comp_over]
    infer_instance
  exact locallyOfFiniteType_of_comp f (Y ↘ S)

/-- To prove a statement independent of a structure of `X` over `S`, one may give `X` the
structure induced by a locally finite-type morphism `f : X ⟶ Y`. If `Y` is locally of finite type
over `S`, so is `X` with this structure, and `f` is a morphism over `S`. -/
lemma Hom.induced_over {X Y : Scheme.{u}} (S : Scheme.{u}) [Y.Over S]
    [LocallyOfFiniteType (Y ↘ S)] (f : X ⟶ Y) [LocallyOfFiniteType f] {P : Prop}
    (h : ∀ [X.Over S] [f.IsOver S] [LocallyOfFiniteType (X ↘ S)], P) : P :=
  letI : X.Over S := ⟨f ≫ Y ↘ S⟩
  haveI : f.IsOver S := ⟨rfl⟩
  haveI : LocallyOfFiniteType (X ↘ S) := inferInstanceAs (LocallyOfFiniteType (f ≫ Y ↘ S))
  h

end AlgebraicGeometry.Scheme
