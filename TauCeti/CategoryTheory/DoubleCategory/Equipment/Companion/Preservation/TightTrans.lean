/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Oplax

/-!
# Tight transformations on preserved companions and conjoints

Any lax or oplax tight transformation `τ : F ⟶ G` between normal double functors commutes with the
unit and counit cells of preserved companions and conjoints (`mapCompanion_unit_vcomp_appLoose`,
`appLoose_vcomp_mapCompanion_counit`, and their `Conjoint` counterparts), and is uniquely
determined on `C.loose` by either of those compatibility equations. Consequently, under the
sliding bijections `slideCompanionEquiv` and `slideConjointEquiv`, the loose component cell
`τ.appLoose C.loose` corresponds to the canonical isomorphism comparing the composites of the
preserved companions (resp. conjoints) with chosen companions (resp. conjoints) of the tight
components `τ.app a` and `τ.app b`.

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

namespace LaxTightTrans

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A lax tight transformation commutes with the units of companions preserved by normal lax
double functors. -/
theorem mapCompanion_unit_vcomp_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit (Category.comp_id (τ.app a)) rfl := by
  dsimp only [LaxDoubleFunctor.mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit) (τ.appLoose C.loose)
      (f₂₃ := τ.app a ≫ G.map (𝟙 a)) (g₂₃ := τ.app a ≫ G.map f),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (τ.appLoose (looseId a)) (G.mapCell C.unit)
      (f₁₂ := τ.app a) (g₁₂ := τ.app a),
    τ.mapUnit_compat a,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnit a) (G.mapCell C.unit)
      (f₂₃ := 𝟙 (G.obj a)) (g₂₃ := G.map f)]

/-- A lax tight transformation commutes with the counits of companions preserved by normal lax
double functors. -/
theorem appLoose_vcomp_mapCompanion_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
        (τ.naturality f) (Category.id_comp (τ.app b)) := by
  dsimp only [LaxDoubleFunctor.mapCompanion]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit)
      (G.mapUnitIso b).inv (f₁₂ := τ.app a ≫ G.map f) (g₁₂ := τ.app b ≫ G.map (𝟙 b)),
    ← τ.naturality_cell C.counit,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b))
      (G.mapUnitIso b).inv (f₂₃ := τ.app b) (g₂₃ := τ.app b),
    τ.appLoose_looseId_vcomp_mapUnitIso_inv b,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnitIso b).inv
      (unitCell (τ.app b)) (f₁₂ := F.map f) (g₁₂ := 𝟙 (F.obj b))]

/-- Pasting `τ.appLoose C.loose` between `(F.mapCompanion C).unit` and `(G.mapCompanion C).counit`
yields `unitCell (τ.app a ≫ G.map f)`. -/
theorem mapCompanion_unit_vcomp_appLoose_vcomp_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f))
      (G.mapCompanion C).counit rfl (Category.comp_id _) =
      unitCell (τ.app a ≫ G.map f) := by
  calc
    vcomp (vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f))
      (G.mapCompanion C).counit rfl (Category.comp_id _)
      = vcomp (F.mapCompanion C).unit
          (vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)))
          (Category.id_comp _) (τ.naturality f) :=
        PseudoDoubleCategory.vcomp_assoc (F.mapCompanion C).unit (τ.appLoose C.loose)
          (G.mapCompanion C).counit (f₂₃ := τ.app a ≫ G.map f) (g₂₃ := τ.app b)
    _ = vcomp (F.mapCompanion C).unit
          (vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
            (τ.naturality f) (Category.id_comp (τ.app b)))
          (Category.id_comp _) (τ.naturality f) :=
        congrArg (vcomp (F.mapCompanion C).unit · _ _) (τ.appLoose_vcomp_mapCompanion_counit C)
    _ = vcomp (vcomp (F.mapCompanion C).unit (F.mapCompanion C).counit
            (Category.id_comp _) (Category.comp_id _))
          (unitCell (τ.app b)) (τ.naturality f) (τ.naturality f) :=
        (PseudoDoubleCategory.vcomp_assoc (F.mapCompanion C).unit (F.mapCompanion C).counit
          (unitCell (τ.app b)) (f₁₂ := F.map f) (g₁₂ := F.map f)).symm
    _ = unitCell (τ.app a ≫ G.map f) := by
        rw [(F.mapCompanion C).unit_vcomp_counit,
          PseudoDoubleCategory.unitCell_comp (F.map f) (τ.app b) (τ.naturality f)]

/-- Under `slideCompanionEquiv`, the loose component `τ.appLoose C.loose` of a lax tight
transformation corresponds to the canonical isomorphism comparing `(F.mapCompanion C).comp Tb`
with `Ta.comp (G.mapCompanion C)`. -/
theorem slideCompanionEquiv_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (Ta : Companion (τ.app a)) (Tb : Companion (τ.app b)) :
    slideCompanionEquiv Ta Tb (τ.appLoose C.loose) =
      ((((F.mapCompanion C).comp Tb).cast (τ.naturality f)).uniqueUpToIso
        (Ta.comp (G.mapCompanion C))).hom :=
  slideCompanionEquiv_eq_uniqueUpToIso_of_counit (F.mapCompanion C) (G.mapCompanion C) Ta Tb
    (τ.naturality f) (τ.appLoose C.loose) (τ.appLoose_vcomp_mapCompanion_counit C)

/-- The slid loose component `slideCompanionEquiv Ta Tb (τ.appLoose C.loose)` is invertible. -/
instance isIsoCell_slideCompanionEquiv_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (Ta : Companion (τ.app a)) (Tb : Companion (τ.app b)) :
    IsIsoCell (slideCompanionEquiv Ta Tb (τ.appLoose C.loose)) := by
  rw [τ.slideCompanionEquiv_appLoose C Ta Tb]
  exact CellIso.isIsoCell _

/-- The loose component `τ.appLoose C.loose` on a companion is uniquely determined by commuting
with the unit cell of `F.mapCompanion C`. -/
theorem eq_appLoose_of_mapCompanion_unit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (β : Cell (F.mapCompanion C).loose (G.mapCompanion C).loose (τ.app a) (τ.app b))
    (hβ : vcomp (F.mapCompanion C).unit β (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit (Category.comp_id (τ.app a)) rfl) :
    β = τ.appLoose C.loose :=
  IsOpcartesianCell.vcomp_ext (F.mapCompanion C).unit
    (Category.id_comp (τ.app a)) (τ.naturality f)
    (hβ.trans (τ.mapCompanion_unit_vcomp_appLoose C).symm)

/-- The loose component `τ.appLoose C.loose` on a companion is uniquely determined by commuting
with the counit cell of `G.mapCompanion C`. -/
theorem eq_appLoose_of_mapCompanion_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (β : Cell (F.mapCompanion C).loose (G.mapCompanion C).loose (τ.app a) (τ.app b))
    (hβ : vcomp β (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
        (τ.naturality f) (Category.id_comp (τ.app b))) :
    β = τ.appLoose C.loose :=
  IsCartesianCell.vcomp_ext (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b))
    (hβ.trans (τ.appLoose_vcomp_mapCompanion_counit C).symm)

/-- A lax tight transformation commutes with the units of conjoints preserved by normal lax
double functors. -/
theorem mapConjoint_unit_vcomp_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit rfl (Category.comp_id (τ.app a)) := by
  dsimp only [LaxDoubleFunctor.mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit) (τ.appLoose C.loose)
      (f₂₃ := τ.app a ≫ G.map f) (g₂₃ := τ.app a ≫ G.map (𝟙 a)),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (τ.appLoose (looseId a)) (G.mapCell C.unit)
      (f₁₂ := τ.app a) (g₁₂ := τ.app a),
    τ.mapUnit_compat a,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnit a) (G.mapCell C.unit)
      (f₂₃ := G.map f) (g₂₃ := 𝟙 (G.obj a))]

/-- A lax tight transformation commutes with the counits of conjoints preserved by normal lax
double functors. -/
theorem appLoose_vcomp_mapConjoint_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) (τ.naturality f) := by
  dsimp only [LaxDoubleFunctor.mapConjoint]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit)
      (G.mapUnitIso b).inv (f₁₂ := τ.app b ≫ G.map (𝟙 b)) (g₁₂ := τ.app a ≫ G.map f),
    ← τ.naturality_cell C.counit,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b))
      (G.mapUnitIso b).inv (f₂₃ := τ.app b) (g₂₃ := τ.app b),
    τ.appLoose_looseId_vcomp_mapUnitIso_inv b,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnitIso b).inv
      (unitCell (τ.app b)) (f₁₂ := 𝟙 (F.obj b)) (g₁₂ := F.map f)]

/-- Pasting `τ.appLoose C.loose` between `(F.mapConjoint C).unit` and `(G.mapConjoint C).counit`
yields `unitCell (τ.app a ≫ G.map f)`. -/
theorem mapConjoint_unit_vcomp_appLoose_vcomp_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)))
      (G.mapConjoint C).counit (Category.comp_id _) rfl =
      unitCell (τ.app a ≫ G.map f) := by
  calc
    vcomp (vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)))
      (G.mapConjoint C).counit (Category.comp_id _) rfl
      = vcomp (F.mapConjoint C).unit
          (vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl)
          (τ.naturality f) (Category.id_comp _) :=
        PseudoDoubleCategory.vcomp_assoc (F.mapConjoint C).unit (τ.appLoose C.loose)
          (G.mapConjoint C).counit (f₂₃ := τ.app b) (g₂₃ := τ.app a ≫ G.map f)
    _ = vcomp (F.mapConjoint C).unit
          (vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
            (Category.id_comp (τ.app b)) (τ.naturality f))
          (τ.naturality f) (Category.id_comp _) :=
        congrArg (vcomp (F.mapConjoint C).unit · _ _) (τ.appLoose_vcomp_mapConjoint_counit C)
    _ = vcomp (vcomp (F.mapConjoint C).unit (F.mapConjoint C).counit
            (Category.comp_id _) (Category.id_comp _))
          (unitCell (τ.app b)) (τ.naturality f) (τ.naturality f) :=
        (PseudoDoubleCategory.vcomp_assoc (F.mapConjoint C).unit (F.mapConjoint C).counit
          (unitCell (τ.app b)) (f₁₂ := F.map f) (g₁₂ := F.map f)).symm
    _ = unitCell (τ.app a ≫ G.map f) := by
        rw [(F.mapConjoint C).unit_vcomp_counit,
          PseudoDoubleCategory.unitCell_comp (F.map f) (τ.app b) (τ.naturality f)]

/-- Under `slideConjointEquiv`, the loose component `τ.appLoose C.loose` of a lax tight
transformation corresponds to the canonical isomorphism comparing `(F.mapConjoint C).comp Tb`
with `Ta.comp (G.mapConjoint C)`. -/
theorem slideConjointEquiv_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (Ta : Conjoint (τ.app a)) (Tb : Conjoint (τ.app b)) :
    slideConjointEquiv Tb Ta (τ.appLoose C.loose) =
      ((((F.mapConjoint C).comp Tb).cast (τ.naturality f)).uniqueUpToIso
        (Ta.comp (G.mapConjoint C))).hom :=
  slideConjointEquiv_eq_uniqueUpToIso_of_counit (F.mapConjoint C) (G.mapConjoint C) Ta Tb
    (τ.naturality f) (τ.appLoose C.loose) (τ.appLoose_vcomp_mapConjoint_counit C)

/-- The slid loose component `slideConjointEquiv Tb Ta (τ.appLoose C.loose)` is invertible. -/
instance isIsoCell_slideConjointEquiv_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (Ta : Conjoint (τ.app a)) (Tb : Conjoint (τ.app b)) :
    IsIsoCell (slideConjointEquiv Tb Ta (τ.appLoose C.loose)) := by
  rw [τ.slideConjointEquiv_appLoose C Ta Tb]
  exact CellIso.isIsoCell _

/-- The loose component `τ.appLoose C.loose` on a conjoint is uniquely determined by commuting
with the unit cell of `F.mapConjoint C`. -/
theorem eq_appLoose_of_mapConjoint_unit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (β : Cell (F.mapConjoint C).loose (G.mapConjoint C).loose (τ.app b) (τ.app a))
    (hβ : vcomp (F.mapConjoint C).unit β (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit rfl (Category.comp_id (τ.app a))) :
    β = τ.appLoose C.loose :=
  IsOpcartesianCell.vcomp_ext (F.mapConjoint C).unit
    (τ.naturality f) (Category.id_comp (τ.app a))
    (hβ.trans (τ.mapConjoint_unit_vcomp_appLoose C).symm)

/-- The loose component `τ.appLoose C.loose` on a conjoint is uniquely determined by commuting
with the counit cell of `G.mapConjoint C`. -/
theorem eq_appLoose_of_mapConjoint_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (β : Cell (F.mapConjoint C).loose (G.mapConjoint C).loose (τ.app b) (τ.app a))
    (hβ : vcomp β (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) (τ.naturality f)) :
    β = τ.appLoose C.loose :=
  IsCartesianCell.vcomp_ext (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl
    (hβ.trans (τ.appLoose_vcomp_mapConjoint_counit C).symm)

end LaxTightTrans

namespace OplaxTightTrans

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- An oplax tight transformation commutes with the units of companions preserved by normal oplax
double functors. -/
theorem mapCompanion_unit_vcomp_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit (Category.comp_id (τ.app a)) rfl := by
  dsimp only [OplaxDoubleFunctor.mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit)
      (τ.appLoose C.loose) (f₂₃ := τ.app a ≫ G.map (𝟙 a)) (g₂₃ := τ.app a ≫ G.map f),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (τ.appLoose (looseId a))
      (G.mapCell C.unit) (f₁₂ := τ.app a) (g₁₂ := τ.app a),
    τ.mapUnitIso_inv_vcomp_appLoose_looseId a,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnitIso a).inv (G.mapCell C.unit)
      (f₂₃ := 𝟙 (G.obj a)) (g₂₃ := G.map f)]

/-- An oplax tight transformation commutes with the counits of companions preserved by normal oplax
double functors. -/
theorem appLoose_vcomp_mapCompanion_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
        (τ.naturality f) (Category.id_comp (τ.app b)) := by
  dsimp only [OplaxDoubleFunctor.mapCompanion]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit) (G.mapUnit b)
      (f₁₂ := τ.app a ≫ G.map f) (g₁₂ := τ.app b ≫ G.map (𝟙 b)),
    ← τ.naturality_cell C.counit,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b)) (G.mapUnit b)
      (f₂₃ := τ.app b) (g₂₃ := τ.app b),
    τ.mapUnit_compat b,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnit b) (unitCell (τ.app b))
      (f₁₂ := F.map f) (g₁₂ := 𝟙 (F.obj b))]

/-- Pasting `τ.appLoose C.loose` between `(F.mapCompanion C).unit` and `(G.mapCompanion C).counit`
yields `unitCell (τ.app a ≫ G.map f)`. -/
theorem mapCompanion_unit_vcomp_appLoose_vcomp_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f))
      (G.mapCompanion C).counit rfl (Category.comp_id _) =
      unitCell (τ.app a ≫ G.map f) := by
  calc
    vcomp (vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f))
      (G.mapCompanion C).counit rfl (Category.comp_id _)
      = vcomp (F.mapCompanion C).unit
          (vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)))
          (Category.id_comp _) (τ.naturality f) :=
        PseudoDoubleCategory.vcomp_assoc (F.mapCompanion C).unit (τ.appLoose C.loose)
          (G.mapCompanion C).counit (f₂₃ := τ.app a ≫ G.map f) (g₂₃ := τ.app b)
    _ = vcomp (F.mapCompanion C).unit
          (vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
            (τ.naturality f) (Category.id_comp (τ.app b)))
          (Category.id_comp _) (τ.naturality f) :=
        congrArg (vcomp (F.mapCompanion C).unit · _ _) (τ.appLoose_vcomp_mapCompanion_counit C)
    _ = vcomp (vcomp (F.mapCompanion C).unit (F.mapCompanion C).counit
            (Category.id_comp _) (Category.comp_id _))
          (unitCell (τ.app b)) (τ.naturality f) (τ.naturality f) :=
        (PseudoDoubleCategory.vcomp_assoc (F.mapCompanion C).unit (F.mapCompanion C).counit
          (unitCell (τ.app b)) (f₁₂ := F.map f) (g₁₂ := F.map f)).symm
    _ = unitCell (τ.app a ≫ G.map f) := by
        rw [(F.mapCompanion C).unit_vcomp_counit,
          PseudoDoubleCategory.unitCell_comp (F.map f) (τ.app b) (τ.naturality f)]

/-- Under `slideCompanionEquiv`, the loose component `τ.appLoose C.loose` of an oplax tight
transformation corresponds to the canonical isomorphism comparing `(F.mapCompanion C).comp Tb`
with `Ta.comp (G.mapCompanion C)`. -/
theorem slideCompanionEquiv_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (Ta : Companion (τ.app a)) (Tb : Companion (τ.app b)) :
    slideCompanionEquiv Ta Tb (τ.appLoose C.loose) =
      ((((F.mapCompanion C).comp Tb).cast (τ.naturality f)).uniqueUpToIso
        (Ta.comp (G.mapCompanion C))).hom :=
  slideCompanionEquiv_eq_uniqueUpToIso_of_counit (F.mapCompanion C) (G.mapCompanion C) Ta Tb
    (τ.naturality f) (τ.appLoose C.loose) (τ.appLoose_vcomp_mapCompanion_counit C)

/-- The slid loose component `slideCompanionEquiv Ta Tb (τ.appLoose C.loose)` is invertible. -/
instance isIsoCell_slideCompanionEquiv_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (Ta : Companion (τ.app a)) (Tb : Companion (τ.app b)) :
    IsIsoCell (slideCompanionEquiv Ta Tb (τ.appLoose C.loose)) := by
  rw [τ.slideCompanionEquiv_appLoose C Ta Tb]
  exact CellIso.isIsoCell _

/-- The loose component `τ.appLoose C.loose` on a companion is uniquely determined by commuting
with the unit cell of `F.mapCompanion C`. -/
theorem eq_appLoose_of_mapCompanion_unit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (β : Cell (F.mapCompanion C).loose (G.mapCompanion C).loose (τ.app a) (τ.app b))
    (hβ : vcomp (F.mapCompanion C).unit β (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit (Category.comp_id (τ.app a)) rfl) :
    β = τ.appLoose C.loose :=
  IsOpcartesianCell.vcomp_ext (F.mapCompanion C).unit
    (Category.id_comp (τ.app a)) (τ.naturality f)
    (hβ.trans (τ.mapCompanion_unit_vcomp_appLoose C).symm)

/-- The loose component `τ.appLoose C.loose` on a companion is uniquely determined by commuting
with the counit cell of `G.mapCompanion C`. -/
theorem eq_appLoose_of_mapCompanion_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (β : Cell (F.mapCompanion C).loose (G.mapCompanion C).loose (τ.app a) (τ.app b))
    (hβ : vcomp β (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
        (τ.naturality f) (Category.id_comp (τ.app b))) :
    β = τ.appLoose C.loose :=
  IsCartesianCell.vcomp_ext (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b))
    (hβ.trans (τ.appLoose_vcomp_mapCompanion_counit C).symm)

/-- An oplax tight transformation commutes with the units of conjoints preserved by normal oplax
double functors. -/
theorem mapConjoint_unit_vcomp_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit rfl (Category.comp_id (τ.app a)) := by
  dsimp only [OplaxDoubleFunctor.mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit)
      (τ.appLoose C.loose) (f₂₃ := τ.app a ≫ G.map f) (g₂₃ := τ.app a ≫ G.map (𝟙 a)),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (τ.appLoose (looseId a))
      (G.mapCell C.unit) (f₁₂ := τ.app a) (g₁₂ := τ.app a),
    τ.mapUnitIso_inv_vcomp_appLoose_looseId a,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnitIso a).inv (G.mapCell C.unit)
      (f₂₃ := G.map f) (g₂₃ := 𝟙 (G.obj a))]

/-- An oplax tight transformation commutes with the counits of conjoints preserved by normal oplax
double functors. -/
theorem appLoose_vcomp_mapConjoint_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) (τ.naturality f) := by
  dsimp only [OplaxDoubleFunctor.mapConjoint]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit) (G.mapUnit b)
      (f₁₂ := τ.app b ≫ G.map (𝟙 b)) (g₁₂ := τ.app a ≫ G.map f),
    ← τ.naturality_cell C.counit,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b)) (G.mapUnit b)
      (f₂₃ := τ.app b) (g₂₃ := τ.app b),
    τ.mapUnit_compat b,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnit b) (unitCell (τ.app b))
      (f₁₂ := 𝟙 (F.obj b)) (g₁₂ := F.map f)]

/-- Pasting `τ.appLoose C.loose` between `(F.mapConjoint C).unit` and `(G.mapConjoint C).counit`
yields `unitCell (τ.app a ≫ G.map f)`. -/
theorem mapConjoint_unit_vcomp_appLoose_vcomp_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)))
      (G.mapConjoint C).counit (Category.comp_id _) rfl =
      unitCell (τ.app a ≫ G.map f) := by
  calc
    vcomp (vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)))
      (G.mapConjoint C).counit (Category.comp_id _) rfl
      = vcomp (F.mapConjoint C).unit
          (vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl)
          (τ.naturality f) (Category.id_comp _) :=
        PseudoDoubleCategory.vcomp_assoc (F.mapConjoint C).unit (τ.appLoose C.loose)
          (G.mapConjoint C).counit (f₂₃ := τ.app b) (g₂₃ := τ.app a ≫ G.map f)
    _ = vcomp (F.mapConjoint C).unit
          (vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
            (Category.id_comp (τ.app b)) (τ.naturality f))
          (τ.naturality f) (Category.id_comp _) :=
        congrArg (vcomp (F.mapConjoint C).unit · _ _) (τ.appLoose_vcomp_mapConjoint_counit C)
    _ = vcomp (vcomp (F.mapConjoint C).unit (F.mapConjoint C).counit
            (Category.comp_id _) (Category.id_comp _))
          (unitCell (τ.app b)) (τ.naturality f) (τ.naturality f) :=
        (PseudoDoubleCategory.vcomp_assoc (F.mapConjoint C).unit (F.mapConjoint C).counit
          (unitCell (τ.app b)) (f₁₂ := F.map f) (g₁₂ := F.map f)).symm
    _ = unitCell (τ.app a ≫ G.map f) := by
        rw [(F.mapConjoint C).unit_vcomp_counit,
          PseudoDoubleCategory.unitCell_comp (F.map f) (τ.app b) (τ.naturality f)]

/-- Under `slideConjointEquiv`, the loose component `τ.appLoose C.loose` of an oplax tight
transformation corresponds to the canonical isomorphism comparing `(F.mapConjoint C).comp Tb`
with `Ta.comp (G.mapConjoint C)`. -/
theorem slideConjointEquiv_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (Ta : Conjoint (τ.app a)) (Tb : Conjoint (τ.app b)) :
    slideConjointEquiv Tb Ta (τ.appLoose C.loose) =
      ((((F.mapConjoint C).comp Tb).cast (τ.naturality f)).uniqueUpToIso
        (Ta.comp (G.mapConjoint C))).hom :=
  slideConjointEquiv_eq_uniqueUpToIso_of_counit (F.mapConjoint C) (G.mapConjoint C) Ta Tb
    (τ.naturality f) (τ.appLoose C.loose) (τ.appLoose_vcomp_mapConjoint_counit C)

/-- The slid loose component `slideConjointEquiv Tb Ta (τ.appLoose C.loose)` is invertible. -/
instance isIsoCell_slideConjointEquiv_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (Ta : Conjoint (τ.app a)) (Tb : Conjoint (τ.app b)) :
    IsIsoCell (slideConjointEquiv Tb Ta (τ.appLoose C.loose)) := by
  rw [τ.slideConjointEquiv_appLoose C Ta Tb]
  exact CellIso.isIsoCell _

/-- The loose component `τ.appLoose C.loose` on a conjoint is uniquely determined by commuting
with the unit cell of `F.mapConjoint C`. -/
theorem eq_appLoose_of_mapConjoint_unit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (β : Cell (F.mapConjoint C).loose (G.mapConjoint C).loose (τ.app b) (τ.app a))
    (hβ : vcomp (F.mapConjoint C).unit β (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit rfl (Category.comp_id (τ.app a))) :
    β = τ.appLoose C.loose :=
  IsOpcartesianCell.vcomp_ext (F.mapConjoint C).unit
    (τ.naturality f) (Category.id_comp (τ.app a))
    (hβ.trans (τ.mapConjoint_unit_vcomp_appLoose C).symm)

/-- The loose component `τ.appLoose C.loose` on a conjoint is uniquely determined by commuting
with the counit cell of `G.mapConjoint C`. -/
theorem eq_appLoose_of_mapConjoint_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (β : Cell (F.mapConjoint C).loose (G.mapConjoint C).loose (τ.app b) (τ.app a))
    (hβ : vcomp β (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) (τ.naturality f)) :
    β = τ.appLoose C.loose :=
  IsCartesianCell.vcomp_ext (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl
    (hβ.trans (τ.appLoose_vcomp_mapConjoint_counit C).symm)

end OplaxTightTrans

end TauCeti
