/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax

/-!
# Companion and conjoint comparisons for double functors

A lax double functor has canonical comparison cells from companions and conjoints of the
mapped tight arrow to the mapped companions and conjoints. For an oplax double functor the
comparisons have the reverse direction. The unit and counit equations characterize these
comparisons without assuming normality or an equipment structure.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

namespace LaxDoubleFunctor

/-- Canonical companion comparison to the image of a chosen companion. -/
noncomputable def companionMap (F : LaxDoubleFunctor D E) {a c : D} {f : a ⟶ c}
    (Cf : Companion f) (Cf' : Companion (F.map f)) : Globular Cf'.loose (F.mapLoose Cf.loose) :=
  IsOpcartesianCell.desc Cf'.unit
    (vcomp (F.mapUnit a) (F.mapCell Cf.unit) (by rw [F.map_id, Category.id_comp])
      (Category.id_comp _))
    (Category.id_comp _) (Category.comp_id _)

/-- Unit equation for the companion comparison. -/
@[simp]
theorem unit_vcomp_companionMap (F : LaxDoubleFunctor D E) {a c : D} {f : a ⟶ c}
    (Cf : Companion f) (Cf' : Companion (F.map f)) :
    vcomp Cf'.unit (companionMap F Cf Cf') (Category.id_comp _) (Category.comp_id _) =
      vcomp (F.mapUnit a) (F.mapCell Cf.unit)
        (by rw [F.map_id, Category.id_comp]) (Category.id_comp _) :=
  IsOpcartesianCell.vcomp_desc Cf'.unit _ _ _

/-- Counit equation for the companion comparison. -/
@[simp]
theorem companionMap_vcomp_counit (F : LaxDoubleFunctor D E) {a c : D} {f : a ⟶ c}
    (Cf : Companion f) (Cf' : Companion (F.map f)) :
    vcomp (companionMap F Cf Cf') (F.mapCell Cf.counit)
        (Category.id_comp _) (by rw [F.map_id, Category.id_comp]) =
      vcomp Cf'.counit (F.mapUnit c) (Category.comp_id _) (Category.comp_id _) := by
  refine IsOpcartesianCell.vcomp_ext Cf'.unit (Category.id_comp _) (Category.comp_id _) ?_
  rw [← PseudoDoubleCategory.vcomp_assoc Cf'.unit (companionMap F Cf Cf') (F.mapCell Cf.counit)
      (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := F.map f) (f₂₃ := F.map f) (g₂₃ := 𝟙 (F.obj c)),
    unit_vcomp_companionMap,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell Cf.unit) (F.mapCell Cf.counit)
      (f₂₃ := F.map f) (g₂₃ := F.map f),
    ← F.mapCell_vcomp Cf.unit Cf.counit (Category.id_comp f) (Category.comp_id f),
    Cf.unit_vcomp_counit, ← F.mapUnit_naturality f,
    ← PseudoDoubleCategory.vcomp_assoc Cf'.unit Cf'.counit (F.mapUnit c)
      (f₁₂ := F.map f) (g₁₂ := F.map f) (f₂₃ := F.map f) (g₂₃ := 𝟙 (F.obj c)),
    Cf'.unit_vcomp_counit]

/-- Canonical conjoint comparison to the image of a chosen conjoint. -/
noncomputable def conjointMap (F : LaxDoubleFunctor D E) {b d : D} {g : b ⟶ d}
    (Cg : Conjoint g) (Cg' : Conjoint (F.map g)) : Globular Cg'.loose (F.mapLoose Cg.loose) :=
  IsOpcartesianCell.desc Cg'.unit
    (vcomp (F.mapUnit b) (F.mapCell Cg.unit) (Category.id_comp _)
      (by rw [F.map_id, Category.id_comp]))
    (Category.comp_id _) (Category.id_comp _)

/-- Unit equation for the conjoint comparison. -/
@[simp]
theorem unit_vcomp_conjointMap (F : LaxDoubleFunctor D E) {b d : D} {g : b ⟶ d}
    (Cg : Conjoint g) (Cg' : Conjoint (F.map g)) :
    vcomp Cg'.unit (conjointMap F Cg Cg') (Category.comp_id _) (Category.id_comp _) =
      vcomp (F.mapUnit b) (F.mapCell Cg.unit)
        (Category.id_comp _) (by rw [F.map_id, Category.id_comp]) :=
  IsOpcartesianCell.vcomp_desc Cg'.unit _ _ _

/-- Counit equation for the conjoint comparison. -/
@[simp]
theorem conjointMap_vcomp_counit (F : LaxDoubleFunctor D E) {b d : D} {g : b ⟶ d}
    (Cg : Conjoint g) (Cg' : Conjoint (F.map g)) :
    vcomp (conjointMap F Cg Cg') (F.mapCell Cg.counit)
        (by rw [F.map_id, Category.id_comp]) (Category.id_comp _) =
      vcomp Cg'.counit (F.mapUnit d) (Category.comp_id _) (Category.comp_id _) := by
  refine IsOpcartesianCell.vcomp_ext Cg'.unit (Category.comp_id _) (Category.id_comp _) ?_
  rw [← PseudoDoubleCategory.vcomp_assoc Cg'.unit (conjointMap F Cg Cg') (F.mapCell Cg.counit)
      (f₁₂ := F.map g) (g₁₂ := 𝟙 (F.obj b)) (f₂₃ := 𝟙 (F.obj d)) (g₂₃ := F.map g),
    unit_vcomp_conjointMap,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnit b) (F.mapCell Cg.unit) (F.mapCell Cg.counit)
      (f₂₃ := F.map g) (g₂₃ := F.map g),
    ← F.mapCell_vcomp Cg.unit Cg.counit (Category.comp_id g) (Category.id_comp g),
    Cg.unit_vcomp_counit, ← F.mapUnit_naturality g,
    ← PseudoDoubleCategory.vcomp_assoc Cg'.unit Cg'.counit (F.mapUnit d)
      (f₁₂ := F.map g) (g₁₂ := F.map g) (f₂₃ := 𝟙 (F.obj d)) (g₂₃ := F.map g),
    Cg'.unit_vcomp_counit]

end LaxDoubleFunctor

namespace OplaxDoubleFunctor

/-- Canonical conjoint comparison from the image of a chosen conjoint. -/
noncomputable def conjointMap (F : OplaxDoubleFunctor D E) {a c : D} {f : a ⟶ c}
    (Cf : Conjoint f) (Cf' : Conjoint (F.map f)) : Globular (F.mapLoose Cf.loose) Cf'.loose :=
  IsCartesianCell.lift Cf'.counit
    (vcomp (F.mapCell Cf.counit) (F.mapUnit c) (by rw [F.map_id, Category.comp_id])
      (Category.comp_id _))
    (Category.id_comp _) (Category.id_comp _)

/-- Counit equation for the conjoint comparison. -/
@[simp]
theorem conjointMap_vcomp_counit (F : OplaxDoubleFunctor D E) {a c : D} {f : a ⟶ c}
    (Cf : Conjoint f) (Cf' : Conjoint (F.map f)) :
    vcomp (conjointMap F Cf Cf') Cf'.counit (Category.id_comp _) (Category.id_comp _) =
      vcomp (F.mapCell Cf.counit) (F.mapUnit c)
        (by rw [F.map_id, Category.comp_id]) (Category.comp_id _) :=
  IsCartesianCell.lift_vcomp Cf'.counit _ _ _

/-- Unit equation for the conjoint comparison. -/
@[simp]
theorem unit_vcomp_conjointMap (F : OplaxDoubleFunctor D E) {a c : D} {f : a ⟶ c}
    (Cf : Conjoint f) (Cf' : Conjoint (F.map f)) :
    vcomp (F.mapCell Cf.unit) (conjointMap F Cf Cf')
        (Category.comp_id _) (by rw [F.map_id, Category.comp_id]) =
      vcomp (F.mapUnit a) Cf'.unit (Category.id_comp _) (Category.id_comp _) := by
  refine IsCartesianCell.vcomp_ext Cf'.counit (Category.comp_id _) (Category.id_comp _) ?_
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapCell Cf.unit) (conjointMap F Cf Cf') Cf'.counit
      (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := F.map f),
    conjointMap_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell Cf.unit) (F.mapCell Cf.counit) (F.mapUnit c)
      (f₁₂ := F.map f) (g₁₂ := F.map f),
    ← F.mapCell_vcomp Cf.unit Cf.counit (Category.comp_id f) (Category.id_comp f),
    Cf.unit_vcomp_counit, F.mapUnit_naturality f,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) Cf'.unit Cf'.counit
      (f₂₃ := F.map f) (g₂₃ := F.map f),
    Cf'.unit_vcomp_counit]

/-- Canonical companion comparison from the image of a chosen companion. -/
noncomputable def companionMap (F : OplaxDoubleFunctor D E) {b d : D} {g : b ⟶ d}
    (Cg : Companion g) (Cg' : Companion (F.map g)) : Globular (F.mapLoose Cg.loose) Cg'.loose :=
  IsCartesianCell.lift Cg'.counit
    (vcomp (F.mapCell Cg.counit) (F.mapUnit d) (Category.comp_id _)
      (by rw [F.map_id, Category.comp_id]))
    (Category.id_comp _) (Category.id_comp _)

/-- Counit equation for the companion comparison. -/
@[simp]
theorem companionMap_vcomp_counit (F : OplaxDoubleFunctor D E) {b d : D} {g : b ⟶ d}
    (Cg : Companion g) (Cg' : Companion (F.map g)) :
    vcomp (companionMap F Cg Cg') Cg'.counit (Category.id_comp _) (Category.id_comp _) =
      vcomp (F.mapCell Cg.counit) (F.mapUnit d)
        (Category.comp_id _) (by rw [F.map_id, Category.comp_id]) :=
  IsCartesianCell.lift_vcomp Cg'.counit _ _ _

/-- Unit equation for the companion comparison. -/
@[simp]
theorem unit_vcomp_companionMap (F : OplaxDoubleFunctor D E) {b d : D} {g : b ⟶ d}
    (Cg : Companion g) (Cg' : Companion (F.map g)) :
    vcomp (F.mapCell Cg.unit) (companionMap F Cg Cg')
        (by rw [F.map_id, Category.comp_id]) (Category.comp_id _) =
      vcomp (F.mapUnit b) Cg'.unit (Category.id_comp _) (Category.id_comp _) := by
  refine IsCartesianCell.vcomp_ext Cg'.counit (Category.id_comp _) (Category.comp_id _) ?_
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapCell Cg.unit) (companionMap F Cg Cg') Cg'.counit
      (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj d)),
    companionMap_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell Cg.unit) (F.mapCell Cg.counit) (F.mapUnit d)
      (f₁₂ := F.map g) (g₁₂ := F.map g),
    ← F.mapCell_vcomp Cg.unit Cg.counit (Category.id_comp g) (Category.comp_id g),
    Cg.unit_vcomp_counit, F.mapUnit_naturality g,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnit b) Cg'.unit Cg'.counit
      (f₂₃ := F.map g) (g₂₃ := F.map g),
    Cg'.unit_vcomp_counit]

end OplaxDoubleFunctor

end TauCeti
