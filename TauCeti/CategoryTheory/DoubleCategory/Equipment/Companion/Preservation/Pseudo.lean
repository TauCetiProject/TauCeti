/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Preservation of companions and conjoints by pseudo double functors

Every pseudo double functor `F : PseudoDoubleFunctor D E` restricts to both a normal lax double
functor `F.toLax` and a normal oplax double functor `F.toOplax`. Their induced companion- and
conjoint-preservation constructions agree (`toLax_mapCompanion_eq_toOplax_mapCompanion` and
`toLax_mapConjoint_eq_toOplax_mapConjoint`), defining `F.mapCompanion` and `F.mapConjoint`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6 (paragraph after Example 6.4).
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

@[simp]
theorem toLax_mapUnitIso (F : PseudoDoubleFunctor D E) (a : D) :
    F.toLax.mapUnitIso a = F.mapUnit a :=
  CellIso.ext_hom (by rw [LaxDoubleFunctor.mapUnitIso_hom, toLax_mapUnit])

@[simp]
theorem toOplax_mapUnitIso (F : PseudoDoubleFunctor D E) (a : D) :
    F.toOplax.mapUnitIso a = (F.mapUnit a).symm :=
  CellIso.ext_hom (by rw [OplaxDoubleFunctor.mapUnitIso_hom, toOplax_mapUnit, CellIso.symm_hom])

/-- For a pseudo double functor, the lax and oplax companion-preservation constructions agree. -/
theorem toLax_mapCompanion_eq_toOplax_mapCompanion (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.toLax.mapCompanion C = F.toOplax.mapCompanion C := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  simp only [LaxDoubleFunctor.mapCompanion_unit, OplaxDoubleFunctor.mapCompanion_unit,
    toLax_mapUnit, toOplax_mapUnitIso, CellIso.symm_inv]
  rfl

/-- For a pseudo double functor, the lax and oplax conjoint-preservation constructions agree. -/
theorem toLax_mapConjoint_eq_toOplax_mapConjoint (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    F.toLax.mapConjoint C = F.toOplax.mapConjoint C := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  simp only [LaxDoubleFunctor.mapConjoint_unit, OplaxDoubleFunctor.mapConjoint_unit,
    toLax_mapUnit, toOplax_mapUnitIso, CellIso.symm_inv]
  rfl

private theorem pseudo_mapCompanion_unit_vcomp_counit (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp
      (vcomp (F.mapUnit a).hom (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (F.mapUnit b).inv
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  have h := (F.toLax.mapCompanion C).unit_vcomp_counit
  simp only [LaxDoubleFunctor.mapCompanion_unit, LaxDoubleFunctor.mapCompanion_counit,
    toLax_mapUnit, toLax_mapUnitIso] at h
  exact h

private theorem pseudo_mapCompanion_hcomp_unit_counit (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapUnit a).hom (F.mapCell C.unit)
            ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (F.mapUnit b).inv
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  have h := (F.toLax.mapCompanion C).leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor
  simp only [LaxDoubleFunctor.mapCompanion_loose, LaxDoubleFunctor.mapCompanion_unit,
    LaxDoubleFunctor.mapCompanion_counit, toLax_mapUnit, toLax_mapUnitIso] at h
  exact h

/-- A pseudo double functor preserves companions of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.mapCompanion C).loose`.
@[expose] def mapCompanion (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnit b).inv
    (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
  unit := vcomp (F.mapUnit a).hom (F.mapCell C.unit)
    ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
  unit_vcomp_counit := by exact pseudo_mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact pseudo_mapCompanion_hcomp_unit_counit F C

@[simp]
theorem mapCompanion_loose (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose :=
  rfl

@[simp]
theorem mapCompanion_unit (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (F.mapUnit a).hom (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) :=
  (rfl)

@[simp]
theorem mapCompanion_counit (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnit b).inv
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) :=
  (rfl)

@[simp]
theorem mapCompanion_eq_toLax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.mapCompanion C = F.toLax.mapCompanion C := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  simp only [mapCompanion_unit, LaxDoubleFunctor.mapCompanion_unit, toLax_mapUnit]
  rfl

theorem mapCompanion_eq_toOplax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.mapCompanion C = F.toOplax.mapCompanion C :=
  (F.mapCompanion_eq_toLax C).trans (F.toLax_mapCompanion_eq_toOplax_mapCompanion C)

private theorem pseudo_mapConjoint_unit_vcomp_counit (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp
      (vcomp (F.mapUnit a).hom (F.mapCell C.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
      (vcomp (F.mapCell C.counit) (F.mapUnit b).inv
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  have h := (F.toLax.mapConjoint C).unit_vcomp_counit
  simp only [LaxDoubleFunctor.mapConjoint_unit, LaxDoubleFunctor.mapConjoint_counit,
    toLax_mapUnit, toLax_mapUnitIso] at h
  exact h

private theorem pseudo_mapConjoint_hcomp_counit_unit (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (vcomp (rightUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapCell C.counit) (F.mapUnit b).inv
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
          (vcomp (F.mapUnit a).hom (F.mapCell C.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  have h := (F.toLax.mapConjoint C).rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor
  simp only [LaxDoubleFunctor.mapConjoint_loose, LaxDoubleFunctor.mapConjoint_unit,
    LaxDoubleFunctor.mapConjoint_counit, toLax_mapUnit, toLax_mapUnitIso] at h
  exact h

/-- A pseudo double functor preserves conjoints of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.mapConjoint C).loose`.
@[expose] def mapConjoint (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnit b).inv
    ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
  unit := vcomp (F.mapUnit a).hom (F.mapCell C.unit)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
  unit_vcomp_counit := by exact pseudo_mapConjoint_unit_vcomp_counit F C
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact pseudo_mapConjoint_hcomp_counit_unit F C

@[simp]
theorem mapConjoint_loose (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).loose = F.mapLoose C.loose :=
  rfl

@[simp]
theorem mapConjoint_unit (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).unit =
      vcomp (F.mapUnit a).hom (F.mapCell C.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) :=
  (rfl)

@[simp]
theorem mapConjoint_counit (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnit b).inv
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) :=
  (rfl)

@[simp]
theorem mapConjoint_eq_toLax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    F.mapConjoint C = F.toLax.mapConjoint C := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  simp only [mapConjoint_unit, LaxDoubleFunctor.mapConjoint_unit, toLax_mapUnit]
  rfl

theorem mapConjoint_eq_toOplax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    F.mapConjoint C = F.toOplax.mapConjoint C :=
  (F.mapConjoint_eq_toLax C).trans (F.toLax_mapConjoint_eq_toOplax_mapConjoint C)

end PseudoDoubleFunctor

end TauCeti
