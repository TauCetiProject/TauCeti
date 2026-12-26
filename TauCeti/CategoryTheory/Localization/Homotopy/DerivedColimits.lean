/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.Homotopy.Colimits
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import TauCeti.CategoryTheory.Limits.HasLimits

/-!
# Derived colimits and homotopy-colimit cocones

An adjunction `adj` between a left derived colimit functor and the localized constant-diagram
functor, compatible with `α` via `hunit`, detects homotopy-colimit cocones by invertibility of the
derived comparison. Mathlib's `CategoryTheory.Adjunction.derived` constructs adjunctions of this
kind, and `CategoryTheory.Adjunction.derivedη_fac_app` is the corresponding compatibility of the
unit.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge Studies in Advanced
  Mathematics 180, Cambridge University Press, 2019, §2.3.14 and Definition 2.3.20.
-/

public section

noncomputable section

namespace CategoryTheory.Localization

open CategoryTheory Category Limits

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type uC} [Category.{vC} C] [HasColimitsOfShape J C]
variable (W : MorphismProperty C)
variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
variable (L : C ⥤ D) [L.IsLocalization W]
variable (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]

/-- The comparison from the value of a left derived colimit functor to the localized point of a
cocone. -/
def derivedColimitComparison {Lcolim : DJ ⥤ D} (α : LJ ⋙ Lcolim ⟶ colim ⋙ L)
    {F : J ⥤ C} (c : Cocone F) : Lcolim.obj (LJ.obj F) ⟶ L.obj c.pt :=
  α.app F ≫ L.map (colimit.desc F c)

/-- The defining equation for the derived-colimit comparison of a cocone. -/
lemma derivedColimitComparison_eq {Lcolim : DJ ⥤ D} (α : LJ ⋙ Lcolim ⟶ colim ⋙ L)
    {F : J ⥤ C} (c : Cocone F) :
    derivedColimitComparison L LJ α c = α.app F ≫ L.map (colimit.desc F c) :=
  (rfl)

variable {Lcolim : DJ ⥤ D} {α : LJ ⋙ Lcolim ⟶ colim ⋙ L}
variable (adj : Lcolim ⊣ homotopyConst W L LJ)
variable (hunit : ∀ F : J ⥤ C,
  adj.unit.app (LJ.obj F) ≫ (homotopyConst W L LJ).map (α.app F) =
    LJ.map ((colimConstAdj (J := J) (C := C)).unit.app F) ≫
      (homotopyConstFac W L LJ).inv.app (colimit F))

include hunit

/-- The derived-adjunction Hom equivalence sends the derived-colimit comparison to the localized
cocone legs. This is the unit-compatibility equation in Hom-equivalence form. -/
@[simp]
lemma homEquiv_derivedColimitComparison {F : J ⥤ C} (c : Cocone F) :
    adj.homEquiv (LJ.obj F) (L.obj c.pt) (derivedColimitComparison L LJ α c) =
      homotopyColimitCoconeι W L LJ c := by
  rw [Adjunction.homEquiv_unit]
  simp only [derivedColimitComparison_eq, Functor.map_comp, ← Category.assoc]
  rw [hunit F, Category.assoc]
  have hfac := (homotopyConstFac W L LJ).inv.naturality (colimit.desc F c)
  simp only [Functor.comp_map] at hfac
  rw [← hfac]
  simp only [← Category.assoc, ← LJ.map_comp,
    colimConstAdj_unit_comp_const_map_desc, homotopyColimitCoconeι_eq]

/-- The derived-adjunction Hom equivalence sends the derived-colimit comparison followed by `f` to
`homotopyColimitMap W L LJ c f`. -/
@[simp]
lemma homEquiv_derivedColimitComparison_comp {F : J ⥤ C} (c : Cocone F)
    {Y : D} (f : L.obj c.pt ⟶ Y) :
    adj.homEquiv (LJ.obj F) Y (derivedColimitComparison L LJ α c ≫ f) =
      homotopyColimitMap W L LJ c f := by
  rw [adj.homEquiv_naturality_right, homEquiv_derivedColimitComparison W L LJ adj hunit c]
  exact (homotopyColimitMap_eq W L LJ c f).symm

/-- At each target, precomposition with the derived-colimit comparison is bijective exactly when
the cocone's homotopy-colimit Hom map is bijective. -/
lemma derivedColimitComparison_comp_bijective_iff {F : J ⥤ C} (c : Cocone F) (Y : D) :
    Function.Bijective (fun f : L.obj c.pt ⟶ Y ↦ derivedColimitComparison L LJ α c ≫ f) ↔
      Function.Bijective (homotopyColimitMap W L LJ c (Y := Y)) := by
  let e := adj.homEquiv (LJ.obj F) Y
  have heq : homotopyColimitMap W L LJ c (Y := Y) =
      e ∘ (fun f : L.obj c.pt ⟶ Y ↦ derivedColimitComparison L LJ α c ≫ f) := by
    funext f
    exact (homEquiv_derivedColimitComparison_comp W L LJ adj hunit c f).symm
  rw [heq]
  exact (Equiv.comp_bijective _ e).symm

/-- If `adj` is compatible with `α` via `hunit`, then a cocone exhibits a homotopy colimit
exactly when its derived-colimit comparison is invertible. -/
theorem isHomotopyColimitCocone_iff_isIso_derivedColimitComparison
    {F : J ⥤ C} (c : Cocone F) :
    IsHomotopyColimitCocone W L LJ c ↔ IsIso (derivedColimitComparison L LJ α c) := by
  rw [isIso_iff_coyoneda_map_bijective]
  constructor
  · intro h Y
    exact (derivedColimitComparison_comp_bijective_iff W L LJ adj hunit c Y).2
      (IsHomotopyColimitCocone.bijective W L LJ h Y)
  · intro h
    apply IsHomotopyColimitCocone.of_bijective
    intro Y
    exact (derivedColimitComparison_comp_bijective_iff W L LJ adj hunit c Y).1 (h Y)

end CategoryTheory.Localization
