/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Oplax

/-!
# Tight transformations and companion or conjoint preservation

This module proves that lax and oplax tight transformations between normal double functors
respect the preserved companions and conjoints constructed in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor`, identifying the loose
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
  -- Slide `τ.appLoose` across `F.mapCell C.unit`, then swap `F.mapUnit` to `G.mapUnit`.
  dsimp only [LaxDoubleFunctor.mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit) (τ.appLoose C.loose)
      (hf₁₂ := (Category.id_comp _).trans (F.map_id a)) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := τ.naturality (𝟙 a)) (hg₂₃ := τ.naturality f)
      (hf := Category.id_comp (τ.app a)) (hg := τ.naturality f)
      (hf' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a))))
      (hg' := Category.id_comp (τ.app a ≫ G.map f)),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (τ.appLoose (looseId a)) (G.mapCell C.unit)
      (hf₁₂ := Category.id_comp (τ.app a)) (hg₁₂ := Category.id_comp (τ.app a))
      (hf₂₃ := rfl) (hg₂₃ := rfl)
      (hf := (congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))
      (hg := rfl) (hf' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a))))
      (hg' := Category.id_comp (τ.app a ≫ G.map f)),
    τ.mapUnit_compat a,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnit a) (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      ((Category.id_comp _).trans (G.map_id a)) (Category.id_comp _)]

/-- A lax tight transformation between normal lax double functors intertwines preserved companion
counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapCompanion_vcomp_counit {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit
        (τ.naturality f).symm (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b)) rfl (Category.id_comp (τ.app b)) := by
  have hinv := GlobularIso.inv_naturality (F.mapUnitIso b) (G.mapUnitIso b)
    (unitCell (τ.app b)) (τ.appLoose (looseId b))
    (by simpa only [LaxDoubleFunctor.mapUnitIso_hom] using (τ.mapUnit_compat b).symm)
  -- Push `τ.appLoose` past `G.mapCell C.counit`, swap `(mapUnitIso b).inv`, then reassociate.
  dsimp only [LaxDoubleFunctor.mapCompanion]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit)
      (G.mapUnitIso b).inv (hf₁₂ := (τ.naturality f).symm)
      (hg₁₂ := (congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (hf₂₃ := Category.comp_id _) (hg₂₃ := (Category.comp_id _).trans (G.map_id b))
      (hf := Category.comp_id (F.map f ≫ τ.app b)) (hg := Category.comp_id (τ.app b))
      (hf' := (τ.naturality f).symm) (hg' := Category.comp_id (τ.app b)),
    τ.appLoose_vcomp_mapCell C.counit (τ.naturality f).symm
      ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))),
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b))
      (G.mapUnitIso b).inv (hf₁₂ := (τ.naturality f).trans (τ.naturality f).symm)
      (hg₁₂ := (τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))))
      (hf₂₃ := Category.comp_id (τ.app b)) (hg₂₃ := Category.comp_id (τ.app b)), hinv,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnitIso b).inv
      (unitCell (τ.app b)) (hf₁₂ := Category.comp_id _)
      (hg₁₂ := (Category.comp_id _).trans (F.map_id b))]

/-- For a lax tight transformation `τ : LaxTightTrans F G` between normal lax double functors,
`τ.appLoose C.loose` equals the canonical cell induced by the naturality square of `τ` at `f`. -/
theorem appLoose_mapCompanion_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Companion f) :
    τ.appLoose C.loose =
      Companion.cellOfCommSq (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f) :=
  Companion.eq_cellOfCommSq_of_unit (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.unit_vcomp_appLoose_mapCompanion C)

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
  -- Slide `τ.appLoose` across `F.mapCell C.unit`, then swap `F.mapUnit` to `G.mapUnit`.
  dsimp only [LaxDoubleFunctor.mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit) (τ.appLoose C.loose)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a))
      (hf₂₃ := τ.naturality f) (hg₂₃ := τ.naturality (𝟙 a))
      (hf := τ.naturality f) (hg := Category.id_comp (τ.app a))
      (hf' := Category.id_comp (τ.app a ≫ G.map f))
      (hg' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (τ.appLoose (looseId a)) (G.mapCell C.unit)
      (hf₁₂ := Category.id_comp (τ.app a)) (hg₁₂ := Category.id_comp (τ.app a))
      (hf₂₃ := rfl) (hg₂₃ := rfl) (hf := rfl)
      (hg := (congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))
      (hf' := Category.id_comp (τ.app a ≫ G.map f)) (hg' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))),
    τ.mapUnit_compat a,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnit a) (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) ((Category.id_comp _).trans (G.map_id a))]

/-- A lax tight transformation between normal lax double functors intertwines preserved conjoint
counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapConjoint_vcomp_counit {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit
        (Category.comp_id (τ.app b)) (τ.naturality f).symm =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) rfl := by
  have hinv := GlobularIso.inv_naturality (F.mapUnitIso b) (G.mapUnitIso b)
    (unitCell (τ.app b)) (τ.appLoose (looseId b))
    (by simpa only [LaxDoubleFunctor.mapUnitIso_hom] using (τ.mapUnit_compat b).symm)
  -- Push `τ.appLoose` past `G.mapCell C.counit`, swap `(mapUnitIso b).inv`, then reassociate.
  dsimp only [LaxDoubleFunctor.mapConjoint]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit)
      (G.mapUnitIso b).inv
      (hf₁₂ := (congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (hg₁₂ := (τ.naturality f).symm)
      (hf₂₃ := (Category.comp_id _).trans (G.map_id b)) (hg₂₃ := Category.comp_id _)
      (hf := Category.comp_id (τ.app b)) (hg := Category.comp_id (F.map f ≫ τ.app b))
      (hf' := Category.comp_id (τ.app b)) (hg' := (τ.naturality f).symm),
    τ.appLoose_vcomp_mapCell C.counit
      ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (τ.naturality f).symm,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b))
      (G.mapUnitIso b).inv (hf₁₂ := (τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))))
      (hg₁₂ := (τ.naturality f).trans (τ.naturality f).symm)
      (hf₂₃ := Category.comp_id (τ.app b)) (hg₂₃ := Category.comp_id (τ.app b)),
    hinv, ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnitIso b).inv
      (unitCell (τ.app b)) (hf₁₂ := (Category.comp_id _).trans (F.map_id b))
      (hg₁₂ := Category.comp_id _)]

/-- For a lax tight transformation `τ : LaxTightTrans F G` between normal lax double functors,
`τ.appLoose C.loose` equals the canonical conjoint cell induced by the naturality square of `τ`
at `f`. -/
theorem appLoose_mapConjoint_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    τ.appLoose C.loose =
      Conjoint.cellOfCommSq (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f) :=
  Conjoint.eq_cellOfCommSq_of_unit (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.unit_vcomp_appLoose_mapConjoint C)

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
companion unit cells with the unit cell of `τ.app a`. -/
theorem unit_vcomp_appLoose_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit
        (Category.comp_id (τ.app a)) rfl := by
  have hinv := GlobularIso.inv_naturality (F.mapUnitIso a) (G.mapUnitIso a)
    (τ.appLoose (looseId a)) (unitCell (τ.app a))
    (by simpa only [OplaxDoubleFunctor.mapUnitIso_hom] using τ.mapUnit_compat a)
  -- Slide `τ.appLoose` across `F.mapCell C.unit`, then swap `(mapUnitIso a).inv`.
  dsimp only [OplaxDoubleFunctor.mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit) (τ.appLoose C.loose)
      (hf₁₂ := (Category.id_comp _).trans (F.map_id a)) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := τ.naturality (𝟙 a)) (hg₂₃ := τ.naturality f)
      (hf := Category.id_comp (τ.app a)) (hg := τ.naturality f)
      (hf' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a))))
      (hg' := Category.id_comp (τ.app a ≫ G.map f)),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (τ.appLoose (looseId a))
      (G.mapCell C.unit)
      (hf₁₂ := Category.id_comp (τ.app a)) (hg₁₂ := Category.id_comp (τ.app a))
      (hf₂₃ := rfl) (hg₂₃ := rfl)
      (hf := (congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a))) (hg := rfl)
      (hf' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a))))
      (hg' := Category.id_comp (τ.app a ≫ G.map f)),
    ← hinv,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnitIso a).inv (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      ((Category.id_comp _).trans (G.map_id a)) (Category.id_comp _)]

/-- An oplax tight transformation between normal oplax double functors intertwines preserved
companion counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapCompanion_vcomp_counit {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit
        (τ.naturality f).symm (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
        rfl (Category.id_comp (τ.app b)) := by
  -- Push `τ.appLoose` past `G.mapCell C.counit`, swap `G.mapUnit` to `F.mapUnit`, then reassociate.
  dsimp only [OplaxDoubleFunctor.mapCompanion]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit) (G.mapUnit b)
      (hf₁₂ := (τ.naturality f).symm)
      (hg₁₂ := (congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (hf₂₃ := Category.comp_id _) (hg₂₃ := (Category.comp_id _).trans (G.map_id b))
      (hf := Category.comp_id (F.map f ≫ τ.app b)) (hg := Category.comp_id (τ.app b))
      (hf' := (τ.naturality f).symm) (hg' := Category.comp_id (τ.app b)),
    τ.appLoose_vcomp_mapCell C.counit (τ.naturality f).symm
      ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))),
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b)) (G.mapUnit b)
      (hf₁₂ := (τ.naturality f).trans (τ.naturality f).symm)
      (hg₁₂ := (τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))))
      (hf₂₃ := Category.comp_id (τ.app b)) (hg₂₃ := Category.comp_id (τ.app b)),
    τ.mapUnit_compat b, ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnit b)
      (unitCell (τ.app b)) (hf₁₂ := Category.comp_id _)
      (hg₁₂ := (Category.comp_id _).trans (F.map_id b))]

/-- For an oplax tight transformation `τ : OplaxTightTrans F G` between normal oplax double
functors, `τ.appLoose C.loose` equals the canonical cell induced by the naturality square of `τ`
at `f`. -/
theorem appLoose_mapCompanion_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Companion f) :
    τ.appLoose C.loose =
      Companion.cellOfCommSq (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f) :=
  Companion.eq_cellOfCommSq_of_unit (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.unit_vcomp_appLoose_mapCompanion C)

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
conjoint unit cells with the unit cell of `τ.app a`. -/
theorem unit_vcomp_appLoose_mapConjoint {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit
        rfl (Category.comp_id (τ.app a)) := by
  have hinv := GlobularIso.inv_naturality (F.mapUnitIso a) (G.mapUnitIso a)
    (τ.appLoose (looseId a)) (unitCell (τ.app a))
    (by simpa only [OplaxDoubleFunctor.mapUnitIso_hom] using τ.mapUnit_compat a)
  -- Slide `τ.appLoose` across `F.mapCell C.unit`, then swap `(mapUnitIso a).inv`.
  dsimp only [OplaxDoubleFunctor.mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit) (τ.appLoose C.loose)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a))
      (hf₂₃ := τ.naturality f) (hg₂₃ := τ.naturality (𝟙 a))
      (hf := τ.naturality f) (hg := Category.id_comp (τ.app a))
      (hf' := Category.id_comp (τ.app a ≫ G.map f))
      (hg' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (τ.appLoose (looseId a))
      (G.mapCell C.unit)
      (hf₁₂ := Category.id_comp (τ.app a)) (hg₁₂ := Category.id_comp (τ.app a))
      (hf₂₃ := rfl) (hg₂₃ := rfl)
      (hf' := Category.id_comp (τ.app a ≫ G.map f))
      (hg' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))),
    ← hinv,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnitIso a).inv (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) ((Category.id_comp _).trans (G.map_id a))]

/-- An oplax tight transformation between normal oplax double functors intertwines preserved
conjoint counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapConjoint_vcomp_counit {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit
        (Category.comp_id (τ.app b)) (τ.naturality f).symm =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) rfl := by
  -- Push `τ.appLoose` past `G.mapCell C.counit`, swap `G.mapUnit` to `F.mapUnit`, then reassociate.
  dsimp only [OplaxDoubleFunctor.mapConjoint]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit) (G.mapUnit b)
      (hf₁₂ := (congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (hg₁₂ := (τ.naturality f).symm)
      (hf₂₃ := (Category.comp_id _).trans (G.map_id b)) (hg₂₃ := Category.comp_id _)
      (hf := Category.comp_id (τ.app b)) (hg := Category.comp_id (F.map f ≫ τ.app b))
      (hf' := Category.comp_id (τ.app b)) (hg' := (τ.naturality f).symm),
    τ.appLoose_vcomp_mapCell C.counit
      ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (τ.naturality f).symm,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b)) (G.mapUnit b)
      (hf₁₂ := (τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))))
      (hg₁₂ := (τ.naturality f).trans (τ.naturality f).symm)
      (hf₂₃ := Category.comp_id (τ.app b)) (hg₂₃ := Category.comp_id (τ.app b)),
    τ.mapUnit_compat b, ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnit b)
      (unitCell (τ.app b)) (hf₁₂ := (Category.comp_id _).trans (F.map_id b))
      (hg₁₂ := Category.comp_id _)]

/-- For an oplax tight transformation `τ : OplaxTightTrans F G` between normal oplax double
functors, `τ.appLoose C.loose` equals the canonical conjoint cell induced by the naturality square
of `τ` at `f`. -/
theorem appLoose_mapConjoint_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    τ.appLoose C.loose =
      Conjoint.cellOfCommSq (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f) :=
  Conjoint.eq_cellOfCommSq_of_unit (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.unit_vcomp_appLoose_mapConjoint C)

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
