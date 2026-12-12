/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Singleton
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Reduction
public import TauCeti.CategoryTheory.Bicategory.Adj.Functor

/-!
# Naturality of adjunction bicategories under representation

Singleton inclusion and recursive path reduction commute with representation-preserving
double functors on the entire bicategories of specified adjunctions. These are equalities
of pseudofunctors, retaining the units and counits of adjunctions, conjugate pairs, and
the identity and composition comparison isomorphisms.

Only horizontal representations are required, so the statements apply to implicit
2-categories with empty vertical generating quiver. For fully represented double functors
we also give the vertical statements by transposition.

The construction uses Mathlib's bicategory of adjunctions by Joël Riou and the lift
`CategoryTheory.Pseudofunctor.mapAdj`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.7.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti

open CategoryTheory

namespace ImplicitDoubleFunctor.PreservesHorizontalRepresentation

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

/-- Singleton inclusion commutes with a representation-preserving double functor on
specified adjunctions, conjugate pairs, and both pseudofunctor comparisons. -/
theorem singletonPseudofunctor_mapAdj_naturality :
    R₁.singletonPseudofunctor.mapAdj.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.mapAdj =
      hF.generatorPseudofunctor.toPseudofunctor.mapAdj.comp
        R₂.singletonPseudofunctor.mapAdj := by
  simpa only [Pseudofunctor.comp_mapAdj] using
    congrArg Pseudofunctor.mapAdj hF.singletonPseudofunctor_naturality

/-- Recursive reduction commutes with a representation-preserving double functor on
specified path adjunctions, conjugate pairs, and both pseudofunctor comparisons. -/
theorem repPseudofunctor_mapAdj_naturality :
    R₁.repPseudofunctor.mapAdj.comp hF.generatorPseudofunctor.toPseudofunctor.mapAdj =
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.mapAdj.comp
        R₂.repPseudofunctor.mapAdj := by
  simpa only [Pseudofunctor.comp_mapAdj] using
    congrArg Pseudofunctor.mapAdj hF.repPseudofunctor_naturality

end ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace RepresentedImplicitDoubleFunctor

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- Horizontal singleton inclusion commutes with a represented double functor on the
entire bicategory of specified adjunctions. -/
theorem horizontal_singletonPseudofunctor_mapAdj_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    R₁.horizontal.singletonPseudofunctor.mapAdj.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.mapAdj =
      F.horizontalGeneratorPseudofunctor.toPseudofunctor.mapAdj.comp
        R₂.horizontal.singletonPseudofunctor.mapAdj :=
  F.horizontal.singletonPseudofunctor_mapAdj_naturality

/-- Horizontal path reduction commutes with a represented double functor on the
entire bicategory of specified adjunctions. -/
theorem horizontal_repPseudofunctor_mapAdj_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    R₁.horizontal.repPseudofunctor.mapAdj.comp
        F.horizontalGeneratorPseudofunctor.toPseudofunctor.mapAdj =
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.mapAdj.comp
        R₂.horizontal.repPseudofunctor.mapAdj :=
  F.horizontal.repPseudofunctor_mapAdj_naturality

/-- Vertical singleton inclusion commutes with a represented double functor on the
entire bicategory of specified adjunctions. -/
theorem vertical_singletonPseudofunctor_mapAdj_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    R₁.vertical.singletonPseudofunctor.mapAdj.comp
        F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.mapAdj =
      F.verticalGeneratorPseudofunctor.toPseudofunctor.mapAdj.comp
        R₂.vertical.singletonPseudofunctor.mapAdj := by
  simpa only [ImplicitDoubleFunctor.transpose_toStrictDoubleFunctor] using
    F.vertical.singletonPseudofunctor_mapAdj_naturality

/-- Vertical path reduction commutes with a represented double functor on the
entire bicategory of specified adjunctions. -/
theorem vertical_repPseudofunctor_mapAdj_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    R₁.vertical.repPseudofunctor.mapAdj.comp
        F.verticalGeneratorPseudofunctor.toPseudofunctor.mapAdj =
      F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.mapAdj.comp
        R₂.vertical.repPseudofunctor.mapAdj := by
  simpa only [ImplicitDoubleFunctor.transpose_toStrictDoubleFunctor] using
    F.vertical.repPseudofunctor_mapAdj_naturality

end RepresentedImplicitDoubleFunctor

end TauCeti
