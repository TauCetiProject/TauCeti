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
    let fX : ForgetEnrichment V D := ForgetEnrichment.of V (F.obj X)
    let fY : ForgetEnrichment V D := ForgetEnrichment.of V (F.obj Y)
    let gX : ForgetEnrichment V D := ForgetEnrichment.of V (G.obj X)
    let gY : ForgetEnrichment V D := ForgetEnrichment.of V (G.obj Y)
    let fMap : (X ⟶[V] Y) ⟶ (fX ⟶[V] fY) := F.map X Y
    let gMap : (X ⟶[V] Y) ⟶ (gX ⟶[V] gY) := G.map X Y
    let aX : fX ⟶ gX := ForgetEnrichment.homOf V (α.app X)
    let aY : fY ⟶ gY := ForgetEnrichment.homOf V (α.app Y)
    let bX : gX ⟶ fX := CategoryTheory.inv aX
    let bY : gY ⟶ fY := CategoryTheory.inv aY
    have hα : fMap ≫ eHomWhiskerLeft V fX aY =
        gMap ≫ eHomWhiskerRight V aX gY := by
      exact (unitGradedNaturality_iff F G X Y (α.app X) (α.app Y)).mp
        (α.naturality X Y)
    have h := congrArg
      (fun k : (X ⟶[V] Y) ⟶ (fX ⟶[V] gY) =>
        k ≫ eHomWhiskerLeft V fX bY ≫ eHomWhiskerRight V bX fY) hα
    have hβ : gMap ≫ eHomWhiskerLeft V gX bY =
        fMap ≫ eHomWhiskerRight V bX fY := by
      symm
      calc
        fMap ≫ eHomWhiskerRight V bX fY =
            fMap ≫ eHomWhiskerLeft V fX (aY ≫ bY) ≫
              eHomWhiskerRight V bX fY := by
          rw [show aY ≫ bY = 𝟙 fY from IsIso.hom_inv_id aY,
            eHomWhiskerLeft_id, Category.id_comp]
        _ = fMap ≫ eHomWhiskerLeft V fX aY ≫
            eHomWhiskerLeft V fX bY ≫ eHomWhiskerRight V bX fY := by
          rw [eHomWhiskerLeft_comp]
          simp only [Category.assoc]
        _ = gMap ≫ eHomWhiskerRight V aX gY ≫
            eHomWhiskerLeft V fX bY ≫ eHomWhiskerRight V bX fY := by
          simpa only [Category.assoc] using h
        _ = gMap ≫ eHomWhiskerLeft V gX bY ≫
            eHomWhiskerRight V aX fY ≫ eHomWhiskerRight V bX fY := by
          simpa only [Category.assoc] using congrArg
            (fun k : (gX ⟶[V] gY) ⟶ (fX ⟶[V] fY) =>
              gMap ≫ k ≫ eHomWhiskerRight V bX fY)
            (eHom_whisker_exchange V aX bY).symm
        _ = gMap ≫ eHomWhiskerLeft V gX bY ≫
            eHomWhiskerRight V (bX ≫ aX) fY := by
          rw [eHomWhiskerRight_comp]
        _ = gMap ≫ eHomWhiskerLeft V gX bY := by
          rw [show bX ≫ aX = 𝟙 gX from IsIso.inv_hom_id aX,
            eHomWhiskerRight_id, Category.comp_id]
    apply (unitGradedNaturality_iff G F X Y _ _).mpr
    simpa only [ForgetEnrichment.homOf_homTo] using! hβ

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
  ext X
  have h : ForgetEnrichment.homOf V ((comp α (inverse α)).app X) =
      ForgetEnrichment.homOf V ((id F).app X) := by
    rw [comp_app_homOf, inverse_app, ForgetEnrichment.homOf_homTo, id_app,
      ForgetEnrichment.homOf_eId]
    exact IsIso.hom_inv_id _
  simpa only [ForgetEnrichment.to_of, ForgetEnrichment.homTo_homOf] using!
    congrArg (ForgetEnrichment.homTo V) h

/-- The inverse followed by its unit-graded transformation is the identity. -/
@[simp]
theorem inverse_comp (α : UnitGradedNatTrans F G)
    [∀ X, IsIso (ForgetEnrichment.homOf V (α.app X))] : comp (inverse α) α = id G := by
  ext X
  have h : ForgetEnrichment.homOf V ((comp (inverse α) α).app X) =
      ForgetEnrichment.homOf V ((id G).app X) := by
    rw [comp_app_homOf, inverse_app, ForgetEnrichment.homOf_homTo, id_app,
      ForgetEnrichment.homOf_eId]
    exact IsIso.inv_hom_id _
  simpa only [ForgetEnrichment.to_of, ForgetEnrichment.homTo_homOf] using!
    congrArg (ForgetEnrichment.homTo V) h

end TauCeti.UnitGradedNatTrans
