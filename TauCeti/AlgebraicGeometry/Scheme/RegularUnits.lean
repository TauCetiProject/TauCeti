/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import TauCeti.CategoryTheory.Sites.Units

/-!
# Regular units and the additive structure sheaf

The sheaf of regular units `𝒪_X^×` applies the units functor to the structure sheaf.
Its group operation is written additively for sheaf cohomology.
The additive structure sheaf is the underlying additive sheaf of the unit module.
The product presheaf `Scheme.unitsAndAdditiveStructurePresheaf` combines regular units
and additive sections, with a sectionwise additive equivalence
`Scheme.unitsAndAdditiveStructurePresheafObjAddEquiv` and coordinatewise restriction laws.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace MonoidalCategory Opposite

attribute [local instance] AddCommGrpCat.cartesianMonoidalCategory

namespace AlgebraicGeometry.Scheme

universe u

/-- The sheaf `𝒪_X^×` of regular units, regarded as a sheaf of additive commutative groups. -/
noncomputable abbrev regularUnitSheaf (X : Scheme.{u}) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (CategoryTheory.Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf

/-- The additive abelian sheaf underlying the structure sheaf `𝒪_X`. -/
noncomputable abbrev additiveStructureSheaf (X : Scheme.{u}) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj (SheafOfModules.unit X.ringCatSheaf)

/-- The sectionwise product of the presheaf of units and the additive structure presheaf. -/
abbrev unitsAndAdditiveStructurePresheaf (X : Scheme.{u}) : X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (X.regularUnitSheaf).obj ⊗ (X.additiveStructureSheaf).obj

/-- The sections over an open are the product of its units, written additively,
and its additive ring of sections. -/
def unitsAndAdditiveStructurePresheafObjAddEquiv (X : Scheme.{u}) (U : X.Opensᵒᵖ) :
    (unitsAndAdditiveStructurePresheaf X).obj U ≃+
      Additive (Γ(X, U.unop))ˣ × Γ(X, U.unop) :=
  -- The presheaf tensor is pointwise, and the cartesian tensor of additive groups is `Prod`.
  AddEquiv.refl _

/-- The sectionwise equivalence evaluates the two coordinates of a section. -/
theorem unitsAndAdditiveStructurePresheafObjAddEquiv_apply (X : Scheme.{u}) (U : X.Opensᵒᵖ)
    (s : (unitsAndAdditiveStructurePresheaf X).obj U) :
    unitsAndAdditiveStructurePresheafObjAddEquiv X U s = s := (rfl)

/-- Restriction applies the section ring homomorphism on each coordinate. -/
theorem unitsAndAdditiveStructurePresheaf_map (X : Scheme.{u}) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (s : (unitsAndAdditiveStructurePresheaf X).obj U) :
    unitsAndAdditiveStructurePresheafObjAddEquiv X V
        ((unitsAndAdditiveStructurePresheaf X).map i s) =
      (Additive.ofMul (Units.map (X.presheaf.map i).hom.toMonoidHom
        (unitsAndAdditiveStructurePresheafObjAddEquiv X U s).1.toMul),
        (X.presheaf.map i) (unitsAndAdditiveStructurePresheafObjAddEquiv X U s).2) :=
  -- The pointwise cartesian tensor maps a restriction by the product of the two restrictions.
  (rfl)

/-- The first coordinate restricts by the induced map on units. -/
@[simp↓]
theorem unitsAndAdditiveStructurePresheaf_map_fst (X : Scheme.{u}) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (s : (unitsAndAdditiveStructurePresheaf X).obj U) :
    (unitsAndAdditiveStructurePresheafObjAddEquiv X V
        ((unitsAndAdditiveStructurePresheaf X).map i s)).1 =
      Additive.ofMul (Units.map (X.presheaf.map i).hom.toMonoidHom
        (unitsAndAdditiveStructurePresheafObjAddEquiv X U s).1.toMul) :=
  congrArg Prod.fst (unitsAndAdditiveStructurePresheaf_map X i s)

/-- The second coordinate restricts by the map on additive sections. -/
@[simp↓]
theorem unitsAndAdditiveStructurePresheaf_map_snd (X : Scheme.{u}) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (s : (unitsAndAdditiveStructurePresheaf X).obj U) :
    (unitsAndAdditiveStructurePresheafObjAddEquiv X V
        ((unitsAndAdditiveStructurePresheaf X).map i s)).2 =
      (X.presheaf.map i) (unitsAndAdditiveStructurePresheafObjAddEquiv X U s).2 :=
  congrArg Prod.snd (unitsAndAdditiveStructurePresheaf_map X i s)

end AlgebraicGeometry.Scheme
