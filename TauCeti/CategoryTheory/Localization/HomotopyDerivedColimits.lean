/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomotopyColimits
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Yoneda

/-!
# Derived colimits and homotopy-colimit cocones

A left derived colimit functor which is left adjoint to the localized constant-diagram functor
detects homotopy-colimit cocones. The comparison associated to a cocone is invertible exactly
when the cocone has the homotopy-colimit universal property. The calculation explicitly transports
the comparison through the Hom equivalence of the derived adjunction and uses compatibility of its
unit with the unit of `colimConstAdj`.
-/

public section

noncomputable section

namespace CategoryTheory.Localization

open CategoryTheory Category Limits

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [SmallCategory J]
variable {C : Type uC} [Category.{vC} C] [HasColimitsOfShape J C]
variable (W : MorphismProperty C)
variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
variable (L : C ⥤ D) [L.IsLocalization W]
variable (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]

/-- The comparison from the value of a left derived colimit functor to the localized point of a
cocone. -/
@[expose] def derivedColimitComparison {Lcolim : DJ ⥤ D} (α : LJ ⋙ Lcolim ⟶ colim ⋙ L)
    {F : J ⥤ C} (c : Cocone F) : Lcolim.obj (LJ.obj F) ⟶ L.obj c.pt :=
  α.app F ≫ L.map (colimit.desc F c)

/-- The defining equation for the derived-colimit comparison of a cocone. -/
lemma derivedColimitComparison_eq {Lcolim : DJ ⥤ D} (α : LJ ⋙ Lcolim ⟶ colim ⋙ L)
    {F : J ⥤ C} (c : Cocone F) :
    derivedColimitComparison L LJ α c = α.app F ≫ L.map (colimit.desc F c) :=
  rfl

/-- The ordinary colimit unit composed with the constant image of a cocone's induced map is the
cocone itself. -/
lemma colimConstAdj_unit_comp_const_map_desc {F : J ⥤ C} (c : Cocone F) :
    (colimConstAdj (J := J) (C := C)).unit.app F ≫
      (Functor.const J).map (colimit.desc F c) = c.ι := by
  ext j
  exact colimit.ι_desc c j

variable {Lcolim : DJ ⥤ D} {α : LJ ⋙ Lcolim ⟶ colim ⋙ L}
variable (adj : Lcolim ⊣ homotopyConst W L LJ)
variable (hunit : ∀ F : J ⥤ C,
  adj.unit.app (LJ.obj F) ≫ (homotopyConst W L LJ).map (α.app F) =
    LJ.map ((colimConstAdj (J := J) (C := C)).unit.app F) ≫
      (homotopyConstFac W L LJ).inv.app (colimit F))

include hunit

/-- The derived-adjunction Hom equivalence sends the derived-colimit comparison to the localized
cocone legs. This is the unit-compatibility equation in Hom-equivalence form. -/
lemma homEquiv_derivedColimitComparison {F : J ⥤ C} (c : Cocone F) :
    adj.homEquiv (LJ.obj F) (L.obj c.pt) (derivedColimitComparison L LJ α c) =
      homotopyColimitCoconeι W L LJ c := by
  rw [Adjunction.homEquiv_unit]
  simp only [derivedColimitComparison, Functor.map_comp, ← Category.assoc]
  rw [hunit F, Category.assoc]
  have hfac := (homotopyConstFac W L LJ).inv.naturality (colimit.desc F c)
  simp only [Functor.comp_map] at hfac
  rw [← hfac]
  simp only [← Category.assoc, ← LJ.map_comp,
    colimConstAdj_unit_comp_const_map_desc, homotopyColimitCoconeι_eq]

/-- Transporting a map postcomposed with the derived-colimit comparison through the derived
adjunction gives the homotopy-colimit Hom map of that map. -/
lemma homEquiv_derivedColimitComparison_comp {F : J ⥤ C} (c : Cocone F)
    {Y : D} (f : L.obj c.pt ⟶ Y) :
    adj.homEquiv (LJ.obj F) Y (derivedColimitComparison L LJ α c ≫ f) =
      homotopyColimitMap W L LJ c f := by
  rw [adj.homEquiv_naturality_right, homEquiv_derivedColimitComparison W L LJ adj hunit c]
  exact homotopyColimitMap_eq W L LJ c f

/-- At each target, precomposition with the derived-colimit comparison is bijective exactly when
the cocone's homotopy-colimit Hom map is bijective. -/
lemma bijective_comp_derivedColimitComparison_iff {F : J ⥤ C} (c : Cocone F) (Y : D) :
    Function.Bijective (fun f : L.obj c.pt ⟶ Y ↦ derivedColimitComparison L LJ α c ≫ f) ↔
      Function.Bijective (homotopyColimitMap W L LJ c (Y := Y)) := by
  let e := adj.homEquiv (LJ.obj F) Y
  have heq : homotopyColimitMap W L LJ c (Y := Y) =
      e ∘ (fun f : L.obj c.pt ⟶ Y ↦ derivedColimitComparison L LJ α c ≫ f) := by
    funext f
    exact (homEquiv_derivedColimitComparison_comp W L LJ adj hunit c f).symm
  rw [heq]
  exact (Equiv.comp_bijective _ e).symm

/-- **ModelCategories §3.1.3.** A cocone exhibits a homotopy colimit exactly when the induced
left-derived-colimit comparison is invertible. The derived pair is part of the roadmap premise;
the equivalence itself is witnessed by the actual derived-adjunction Hom equivalence and the
stated unit compatibility. -/
theorem isHomotopyColimitCocone_iff_isIso_derivedColimitComparison
    [_hLcolim : Lcolim.IsLeftDerivedFunctor α (W.functorCategory J)]
    {F : J ⥤ C} (c : Cocone F) :
    IsHomotopyColimitCocone W L LJ c ↔ IsIso (derivedColimitComparison L LJ α c) := by
  rw [isIso_iff_coyoneda_map_bijective]
  constructor
  · intro h Y
    exact (bijective_comp_derivedColimitComparison_iff W L LJ adj hunit c Y).2
      (IsHomotopyColimitCocone.bijective W L LJ h Y)
  · intro h
    apply IsHomotopyColimitCocone.of_bijective
    intro Y
    exact (bijective_comp_derivedColimitComparison_iff W L LJ adj hunit c Y).1 (h Y)

end CategoryTheory.Localization
