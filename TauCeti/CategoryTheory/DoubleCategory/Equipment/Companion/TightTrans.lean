/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Oplax

/-!
# Tight transformations and companion or conjoint preservation

This module proves that lax and oplax tight transformations between normal double functors
respect the preserved companions and conjoints constructed in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Lax` and
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Oplax`, identifying the loose
component of a transformation at a companion or conjoint with the canonical commutative-square cell
from `TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.CommSq`.

## Main declarations

* `TauCeti.LaxTightTrans.appLoose_mapCompanion_eq_cellOfCommSq` and
  `TauCeti.LaxTightTrans.appLoose_mapConjoint_eq_cellOfCommSq`: for a lax tight transformation
  `τ : LaxTightTrans F G` between normal lax double functors, `τ.appLoose C.loose` equals the
  canonical cell associated to the naturality square of `τ` at `f`.
* `TauCeti.OplaxTightTrans.appLoose_mapCompanion_eq_cellOfCommSq` and
  `TauCeti.OplaxTightTrans.appLoose_mapConjoint_eq_cellOfCommSq`: the analogous compatibility laws
  for oplax tight transformations between normal oplax double functors.
* `TauCeti.LaxTightTrans.slide_appLoose_mapCompanion_eq_uniqueUpToIso_hom`,
  `TauCeti.LaxTightTrans.slide_appLoose_mapConjoint_eq_uniqueUpToIso_hom`,
  `TauCeti.OplaxTightTrans.slide_appLoose_mapCompanion_eq_uniqueUpToIso_hom`, and
  `TauCeti.OplaxTightTrans.slide_appLoose_mapConjoint_eq_uniqueUpToIso_hom`: sliding formulas
  identifying the slid component of `τ` with `uniqueUpToIso.hom`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6, after Example 6.4.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Compatibility of lax tight transformations -/

namespace LaxTightTrans

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F G : LaxDoubleFunctor D E} [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)

/-- A lax tight transformation between normal lax double functors intertwines preserved companion
unit cells with the unit cell of `τ.app a`. -/
theorem unit_vcomp_appLoose_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit
        (Category.comp_id (τ.app a)) rfl := by
  exact τ.unit_vcomp_mapCell_appLoose C.unit _ _ _ _ _ _ _ _

/-- For a lax tight transformation `τ : LaxTightTrans F G` between normal lax double functors,
`τ.appLoose C.loose` equals the canonical cell induced by the naturality square of `τ` at `f`. -/
theorem appLoose_mapCompanion_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Companion f) :
    τ.appLoose C.loose =
      Companion.cellOfCommSq (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f) :=
  Companion.eq_cellOfCommSq_of_unit (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.unit_vcomp_appLoose_mapCompanion C)

/-- A lax tight transformation between normal lax double functors intertwines preserved companion
counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapCompanion_vcomp_counit {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit
        (τ.naturality f).symm (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b)) rfl (Category.id_comp (τ.app b)) := by
  rw [τ.appLoose_mapCompanion_eq_cellOfCommSq C]
  exact Companion.cellOfCommSq_vcomp_counit (F.mapCompanion C) (G.mapCompanion C)
    (τ.naturality f)

/-- Sliding `τ.appLoose C.loose` along companions `H : Companion (τ.app a)` and
`K : Companion (τ.app b)` gives `uniqueUpToIso.hom` for the naturality square `(F.map f, G.map f)`
of `τ`. -/
theorem slide_appLoose_mapCompanion_eq_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (C : Companion f)
    (H : Companion (τ.app a)) (K : Companion (τ.app b)) :
    vcomp (leftUnitorInv ((F.mapCompanion C).loose ⊙ K.loose))
        (PseudoDoubleCategoryStruct.hcomp H.unit
          (vcomp (PseudoDoubleCategoryStruct.hcomp (τ.appLoose C.loose) K.counit)
            (rightUnitor (G.mapCompanion C).loose) (Category.comp_id _) (Category.comp_id _)))
        (Category.id_comp _) (Category.id_comp _) =
      ((((F.mapCompanion C).comp K).cast (τ.naturality f)).uniqueUpToIso
        (H.comp (G.mapCompanion C))).hom := by
  rw [τ.appLoose_mapCompanion_eq_cellOfCommSq C]
  exact Companion.slide_cellOfCommSq_eq_uniqueUpToIso_hom (F.mapCompanion C) (G.mapCompanion C)
    H K (τ.naturality f)

/-- A lax tight transformation between normal lax double functors intertwines preserved conjoint
unit cells with the unit cell of `τ.app a`. -/
theorem unit_vcomp_appLoose_mapConjoint {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit
        rfl (Category.comp_id (τ.app a)) := by
  exact τ.unit_vcomp_mapCell_appLoose C.unit _ _ _ _ _ _ _ _

/-- For a lax tight transformation `τ : LaxTightTrans F G` between normal lax double functors,
`τ.appLoose C.loose` equals the canonical conjoint cell induced by the naturality square of `τ`
at `f`. -/
theorem appLoose_mapConjoint_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    τ.appLoose C.loose =
      Conjoint.cellOfCommSq (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f) :=
  Conjoint.eq_cellOfCommSq_of_unit (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.unit_vcomp_appLoose_mapConjoint C)

/-- A lax tight transformation between normal lax double functors intertwines preserved conjoint
counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapConjoint_vcomp_counit {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit
        (Category.comp_id (τ.app b)) (τ.naturality f).symm =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) rfl := by
  rw [τ.appLoose_mapConjoint_eq_cellOfCommSq C]
  exact Conjoint.cellOfCommSq_vcomp_counit (F.mapConjoint C) (G.mapConjoint C)
    (τ.naturality f)

/-- Sliding `τ.appLoose C.loose` along conjoints `H : Conjoint (τ.app a)` and
`K : Conjoint (τ.app b)` gives `uniqueUpToIso.hom` for the naturality square `(F.map f, G.map f)`
of `τ`. -/
theorem slide_appLoose_mapConjoint_eq_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (H : Conjoint (τ.app a)) (K : Conjoint (τ.app b)) :
    vcomp (rightUnitorInv (K.loose ⊙ (F.mapConjoint C).loose))
        (PseudoDoubleCategoryStruct.hcomp
          (vcomp (PseudoDoubleCategoryStruct.hcomp K.counit (τ.appLoose C.loose))
            (leftUnitor (G.mapConjoint C).loose) (Category.comp_id _) (Category.comp_id _))
          H.unit)
        (Category.id_comp _) (Category.id_comp _) =
      ((((F.mapConjoint C).comp K).cast (τ.naturality f)).uniqueUpToIso
        (H.comp (G.mapConjoint C))).hom := by
  rw [τ.appLoose_mapConjoint_eq_cellOfCommSq C]
  exact Conjoint.slide_cellOfCommSq_eq_uniqueUpToIso_hom (F.mapConjoint C) (G.mapConjoint C)
    H K (τ.naturality f)

end

end LaxTightTrans

/-! ### Compatibility of oplax tight transformations -/

namespace OplaxTightTrans

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F G : OplaxDoubleFunctor D E} [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)

/-- An oplax tight transformation between normal oplax double functors intertwines preserved
companion counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapCompanion_vcomp_counit {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit
        (τ.naturality f).symm (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
        rfl (Category.id_comp (τ.app b)) := by
  exact τ.appLoose_vcomp_mapCell_mapUnit C.counit _ _ _ _ _ _ _ _

/-- For an oplax tight transformation `τ : OplaxTightTrans F G` between normal oplax double
functors, `τ.appLoose C.loose` equals the canonical cell induced by the naturality square of `τ`
at `f`. -/
theorem appLoose_mapCompanion_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Companion f) :
    τ.appLoose C.loose =
      Companion.cellOfCommSq (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f) :=
  Companion.eq_cellOfCommSq_of_counit (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.appLoose_mapCompanion_vcomp_counit C)

/-- An oplax tight transformation between normal oplax double functors intertwines preserved
companion unit cells with the unit cell of `τ.app a`. -/
theorem unit_vcomp_appLoose_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit
        (Category.comp_id (τ.app a)) rfl := by
  rw [τ.appLoose_mapCompanion_eq_cellOfCommSq C]
  exact Companion.unit_vcomp_cellOfCommSq (F.mapCompanion C) (G.mapCompanion C)
    (τ.naturality f)

/-- Sliding `τ.appLoose C.loose` along companions `H : Companion (τ.app a)` and
`K : Companion (τ.app b)` gives `uniqueUpToIso.hom` for the naturality square `(F.map f, G.map f)`
of `τ`. -/
theorem slide_appLoose_mapCompanion_eq_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (C : Companion f)
    (H : Companion (τ.app a)) (K : Companion (τ.app b)) :
    vcomp (leftUnitorInv ((F.mapCompanion C).loose ⊙ K.loose))
        (PseudoDoubleCategoryStruct.hcomp H.unit
          (vcomp (PseudoDoubleCategoryStruct.hcomp (τ.appLoose C.loose) K.counit)
            (rightUnitor (G.mapCompanion C).loose)
            (Category.comp_id _) (Category.comp_id _)))
        (Category.id_comp _) (Category.id_comp _) =
      ((((F.mapCompanion C).comp K).cast (τ.naturality f)).uniqueUpToIso
        (H.comp (G.mapCompanion C))).hom := by
  rw [τ.appLoose_mapCompanion_eq_cellOfCommSq C]
  exact Companion.slide_cellOfCommSq_eq_uniqueUpToIso_hom (F.mapCompanion C) (G.mapCompanion C)
    H K (τ.naturality f)

/-- An oplax tight transformation between normal oplax double functors intertwines preserved
conjoint counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapConjoint_vcomp_counit {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit
        (Category.comp_id (τ.app b)) (τ.naturality f).symm =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) rfl := by
  exact τ.appLoose_vcomp_mapCell_mapUnit C.counit _ _ _ _ _ _ _ _

/-- For an oplax tight transformation `τ : OplaxTightTrans F G` between normal oplax double
functors, `τ.appLoose C.loose` equals the canonical conjoint cell induced by the naturality square
of `τ` at `f`. -/
theorem appLoose_mapConjoint_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    τ.appLoose C.loose =
      Conjoint.cellOfCommSq (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f) :=
  Conjoint.eq_cellOfCommSq_of_counit (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.appLoose_mapConjoint_vcomp_counit C)

/-- An oplax tight transformation between normal oplax double functors intertwines preserved
conjoint unit cells with the unit cell of `τ.app a`. -/
theorem unit_vcomp_appLoose_mapConjoint {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit
        rfl (Category.comp_id (τ.app a)) := by
  rw [τ.appLoose_mapConjoint_eq_cellOfCommSq C]
  exact Conjoint.unit_vcomp_cellOfCommSq (F.mapConjoint C) (G.mapConjoint C)
    (τ.naturality f)

/-- Sliding `τ.appLoose C.loose` along conjoints `H : Conjoint (τ.app a)` and
`K : Conjoint (τ.app b)` gives `uniqueUpToIso.hom` for the naturality square `(F.map f, G.map f)`
of `τ`. -/
theorem slide_appLoose_mapConjoint_eq_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (H : Conjoint (τ.app a)) (K : Conjoint (τ.app b)) :
    vcomp (rightUnitorInv (K.loose ⊙ (F.mapConjoint C).loose))
        (PseudoDoubleCategoryStruct.hcomp
          (vcomp (PseudoDoubleCategoryStruct.hcomp K.counit (τ.appLoose C.loose))
            (leftUnitor (G.mapConjoint C).loose) (Category.comp_id _) (Category.comp_id _))
          H.unit)
        (Category.id_comp _) (Category.id_comp _) =
      ((((F.mapConjoint C).comp K).cast (τ.naturality f)).uniqueUpToIso
        (H.comp (G.mapConjoint C))).hom := by
  rw [τ.appLoose_mapConjoint_eq_cellOfCommSq C]
  exact Conjoint.slide_cellOfCommSq_eq_uniqueUpToIso_hom (F.mapConjoint C) (G.mapConjoint C)
    H K (τ.naturality f)

end

end OplaxTightTrans

end TauCeti
