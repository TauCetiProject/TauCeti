/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Enriched.NaturalTransformation

/-!
# Inverses of unit-graded natural transformations

A given unit-graded transformation whose ordinary components are isomorphisms has an inverse.
Its full enriched naturality follows by conjugating the original whole-hom square with inverse
whiskerings. No assumption that the tensor unit detects morphisms is required.
-/

public section

open CategoryTheory MonoidalCategory

universe v w uC uD

namespace TauCeti.UnitGradedNatTrans

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type uC} {D : Type uD} [EnrichedCategory V C] [EnrichedCategory V D]
variable {F G : EnrichedFunctor V C D}

/-- Invert a given unit-graded transformation with invertible ordinary components. -/
noncomputable def inverse (α : UnitGradedNatTrans F G)
    [∀ X, IsIso (ForgetEnrichment.homOf V (α.app X))] : UnitGradedNatTrans G F where
  app X := ForgetEnrichment.homTo V
    (CategoryTheory.inv (ForgetEnrichment.homOf V (α.app X)))
  naturality X Y := by
    apply (unitGradedNaturality_iff G F X Y _ _).mpr
    change G.map X Y ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (G.obj X))
        (CategoryTheory.inv (ForgetEnrichment.homOf V (α.app Y))) =
      F.map X Y ≫ eHomWhiskerRight V
        (CategoryTheory.inv (ForgetEnrichment.homOf V (α.app X)))
        (ForgetEnrichment.of V (F.obj Y))
    exact comp_eHomWhiskerLeft_inv_eq_comp_eHomWhiskerRight_inv_forgetEnrichment (V := V)
      (F.map X Y) (G.map X Y)
      (ForgetEnrichment.homOf V (α.app X))
      (ForgetEnrichment.homOf V (α.app Y))
      ((unitGradedNaturality_iff F G X Y (α.app X) (α.app Y)).mp
        (α.naturality X Y))

/-- The inverse component is the inverse ordinary morphism, expressed as a unit-shaped map. -/
@[simp]
theorem inverse_app (α : UnitGradedNatTrans F G)
    [∀ X, IsIso (ForgetEnrichment.homOf V (α.app X))] (X : C) :
    (inverse α).app X = ForgetEnrichment.homTo V
      (CategoryTheory.inv (ForgetEnrichment.homOf V (α.app X))) := by
  rfl

/-- A unit-graded transformation followed by its inverse is the identity. -/
@[simp]
theorem comp_inverse (α : UnitGradedNatTrans F G)
    [∀ X, IsIso (ForgetEnrichment.homOf V (α.app X))] : comp α (inverse α) = id F := by
  apply ext_homOf
  intro X
  simp

/-- The inverse followed by its unit-graded transformation is the identity. -/
@[simp]
theorem inverse_comp (α : UnitGradedNatTrans F G)
    [∀ X, IsIso (ForgetEnrichment.homOf V (α.app X))] : comp (inverse α) α = id G := by
  apply ext_homOf
  intro X
  simp

end TauCeti.UnitGradedNatTrans
