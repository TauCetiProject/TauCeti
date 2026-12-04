/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory

/-!
# Strictness under represented double isomorphisms

A represented double isomorphism induces strictly inverse strict 2-functors on
both generator bicategories. Consequently strictness of either generator
bicategory is equivalent to strictness of its image. This includes the coherence
maps: associators and unitors are equality isomorphisms on one side precisely
when they are on the other.

In particular, to extract both sides of a represented double isomorphism as
ordinary strict double categories, it suffices to establish strictness of the
two generator bicategories on one side. The results are explicit equivalences
of propositions rather than instances, to avoid loops in typeclass search.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definition 3.12 and
  Corollary 3.14.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti.RepresentedImplicitDoubleIso

open CategoryTheory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- A represented double isomorphism preserves and reflects strictness of the
horizontal generator bicategory, including its coherence isomorphisms. -/
theorem horizontal_strict_iff (e : RepresentedImplicitDoubleIso R₁ R₂) :
    Bicategory.Strict R₁.horizontal.GeneratorBicategory ↔
      Bicategory.Strict R₂.horizontal.GeneratorBicategory := by
  constructor <;> intro h
  · exact e.inv.horizontalGeneratorPseudofunctor.strict_of_comp_eq_id
      e.hom.horizontalGeneratorPseudofunctor e.horizontalGeneratorPseudofunctor_inv_hom_id
  · exact e.hom.horizontalGeneratorPseudofunctor.strict_of_comp_eq_id
      e.inv.horizontalGeneratorPseudofunctor e.horizontalGeneratorPseudofunctor_hom_inv_id

/-- A represented double isomorphism preserves and reflects strictness of the
vertical generator bicategory, including its coherence isomorphisms. -/
theorem vertical_strict_iff (e : RepresentedImplicitDoubleIso R₁ R₂) :
    Bicategory.Strict R₁.vertical.GeneratorBicategory ↔
      Bicategory.Strict R₂.vertical.GeneratorBicategory := by
  constructor <;> intro h
  · exact e.inv.verticalGeneratorPseudofunctor.strict_of_comp_eq_id
      e.hom.verticalGeneratorPseudofunctor e.verticalGeneratorPseudofunctor_inv_hom_id
  · exact e.hom.verticalGeneratorPseudofunctor.strict_of_comp_eq_id
      e.inv.verticalGeneratorPseudofunctor e.verticalGeneratorPseudofunctor_hom_inv_id

end TauCeti.RepresentedImplicitDoubleIso
