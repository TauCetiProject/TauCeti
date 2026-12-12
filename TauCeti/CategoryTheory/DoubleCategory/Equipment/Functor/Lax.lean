/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp

/-!
# Lax double functors between equipments

A lax double functor `F : LaxDoubleFunctor D E` between equipments (without assuming normality)
preserves all cartesian cells (`LaxDoubleFunctor.isCartesianCell_mapCell`), and therefore sends
restrictions in `D` to restrictions in `E` (`LaxDoubleFunctor.mapRestriction`). Equivalently, on
categories of loose arrows, `F.mapLooseArrow` sends strongly cartesian morphisms for
`PseudoDoubleCategory.srcTgt D` to strongly cartesian morphisms for `PseudoDoubleCategory.srcTgt E`,
so `F` is a morphism of fibrations.

By uniqueness of restrictions, `F` admits canonical globular comparison isomorphisms
`F.restrictIso f n g : F.mapLoose (IsEquipment.restrict f n g) ≅
  IsEquipment.restrict (F.map f) (F.mapLoose n) (F.map g)`,
natural in `n` (`restrictIso_naturality`) and compatible with tight composition of restrictions
(`restrictIso_comp`), loose composition of restrictions (`restrictIso_looseComp`), and identity and
composition of lax double functors (`id_restrictIso`, `comp_restrictIso_hom`).

## Main declarations

* `TauCeti.LaxDoubleFunctor.isCartesianCell_mapCell_of_companion_of_conjoint` and
  `TauCeti.LaxDoubleFunctor.isCartesianCell_mapCell`: preservation of cartesian cells by an
  arbitrary lax double functor when the relevant companions and conjoints exist.
* `TauCeti.LaxDoubleFunctor.mapRestriction`: the induced restriction of `F.mapLoose n` along
  `(F.map f, F.map g)`.
* `TauCeti.LaxDoubleFunctor.restrictIso`: canonical globular isomorphism between
  `F.mapLoose (IsEquipment.restrict f n g)` and
  `IsEquipment.restrict (F.map f) (F.mapLoose n) (F.map g)`, with naturality, tight-composition,
  loose-composition, and functoriality laws.
* `TauCeti.LaxDoubleFunctor.isStronglyCartesian_mapLooseArrow_map`: `F.mapLooseArrow` preserves
  strongly cartesian morphisms for `srcTgt`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 6.8 (Proposition 6.4 in the published version).
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti.LaxDoubleFunctor

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section Helpers

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

private theorem mapGlobular_leftUnitorInv (F : LaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    F.mapGlobular (leftUnitorInv m) =
      Globular.comp (leftUnitorInv (F.mapLoose m))
        (Globular.comp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m))
          (F.mapComp (looseId a) m)) := by
  rw [Globular.comp_def, ← leftUnitorIso_inv (F.mapLoose m), eq_comm,
    CellIso.inv_vcomp_eq_iff, ← leftUnitorIso_inv m, ← PrelaxDoubleFunctor.mapGlobularIso_inv,
    CellIso.eq_vcomp_inv_iff]
  simpa only [PrelaxDoubleFunctor.mapGlobularIso_hom, leftUnitorIso_hom,
    ← Globular.comp_def, Globular.comp_assoc] using F.mapUnit_left m

private theorem mapGlobular_rightUnitorInv (F : LaxDoubleFunctor D E) {a b : D}
    (m : Loose a b) :
    F.mapGlobular (rightUnitorInv m) =
      Globular.comp (rightUnitorInv (F.mapLoose m))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
          (F.mapComp m (looseId b))) := by
  rw [Globular.comp_def, ← rightUnitorIso_inv (F.mapLoose m), eq_comm,
    CellIso.inv_vcomp_eq_iff, ← rightUnitorIso_inv m, ← PrelaxDoubleFunctor.mapGlobularIso_inv,
    CellIso.eq_vcomp_inv_iff]
  simpa only [PrelaxDoubleFunctor.mapGlobularIso_hom, rightUnitorIso_hom,
    ← Globular.comp_def, Globular.comp_assoc] using F.mapUnit_right m

private noncomputable def companionMap (F : LaxDoubleFunctor D E) {a c : D} {f : a ⟶ c}
    (Cf : Companion f) (Cf' : Companion (F.map f)) : Globular Cf'.loose (F.mapLoose Cf.loose) :=
  IsOpcartesianCell.desc Cf'.unit
    (vcomp (F.mapUnit a) (F.mapCell Cf.unit) (by rw [F.map_id, Category.id_comp])
      (Category.id_comp _))
    (Category.id_comp _) (Category.comp_id _)

private theorem unit_vcomp_companionMap (F : LaxDoubleFunctor D E) {a c : D} {f : a ⟶ c}
    (Cf : Companion f) (Cf' : Companion (F.map f)) :
    vcomp Cf'.unit (companionMap F Cf Cf') (Category.id_comp _) (Category.comp_id _) =
      vcomp (F.mapUnit a) (F.mapCell Cf.unit)
        (by rw [F.map_id, Category.id_comp]) (Category.id_comp _) :=
  IsOpcartesianCell.vcomp_desc Cf'.unit _ _ _

private theorem companionMap_vcomp_counit (F : LaxDoubleFunctor D E) {a c : D} {f : a ⟶ c}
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

private noncomputable def conjointMap (F : LaxDoubleFunctor D E) {b d : D} {g : b ⟶ d}
    (Cg : Conjoint g) (Cg' : Conjoint (F.map g)) : Globular Cg'.loose (F.mapLoose Cg.loose) :=
  IsOpcartesianCell.desc Cg'.unit
    (vcomp (F.mapUnit b) (F.mapCell Cg.unit) (Category.id_comp _)
      (by rw [F.map_id, Category.id_comp]))
    (Category.comp_id _) (Category.id_comp _)

private theorem unit_vcomp_conjointMap (F : LaxDoubleFunctor D E) {b d : D} {g : b ⟶ d}
    (Cg : Conjoint g) (Cg' : Conjoint (F.map g)) :
    vcomp Cg'.unit (conjointMap F Cg Cg') (Category.comp_id _) (Category.id_comp _) =
      vcomp (F.mapUnit b) (F.mapCell Cg.unit)
        (Category.id_comp _) (by rw [F.map_id, Category.id_comp]) :=
  IsOpcartesianCell.vcomp_desc Cg'.unit _ _ _

private theorem conjointMap_vcomp_counit (F : LaxDoubleFunctor D E) {b d : D} {g : b ⟶ d}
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

private theorem ofCompanionLeft_comparison_vcomp (F : LaxDoubleFunctor D E) {a c d : D}
    {f : a ⟶ c} (Cf : Companion f) (Cf' : Companion (F.map f)) (n : Loose c d) :
    vcomp (Globular.comp (Globular.whiskerRight (companionMap F Cf Cf') (F.mapLoose n))
        (F.mapComp Cf.loose n))
      (F.mapCell (Restriction.ofCompanionLeft Cf n).cell)
      (Category.id_comp (F.map f)) (by rw [F.map_id, Category.id_comp]) =
      (Restriction.ofCompanionLeft Cf' (F.mapLoose n)).cell := by
  have hleft : vcomp (Globular.whiskerRight (F.mapUnit c) (F.mapLoose n))
      (vcomp (F.mapComp (looseId c) n) (F.mapCell (leftUnitor n))
        (Category.id_comp (F.map (𝟙 c))) (Category.id_comp (F.map (𝟙 d))))
      (Category.id_comp (F.map (𝟙 c))) (Category.id_comp (F.map (𝟙 d))) =
      Cell.cast (leftUnitor (F.mapLoose n)) (F.map_id c).symm (F.map_id d).symm := by
    rw [F.mapCell_globular (leftUnitor n), PseudoDoubleCategory.vcomp_cast_right,
      ← PseudoDoubleCategory.cast_vcomp (α := F.mapComp (looseId c) n)
        (hf₁ := Category.id_comp _) (hg₁ := Category.id_comp _)
        (hf₂ := (F.map_id c).symm) (hg₂ := (F.map_id d).symm),
      PseudoDoubleCategory.vcomp_cast_right,
      ← PseudoDoubleCategory.cast_vcomp (α := Globular.whiskerRight (F.mapUnit c) (F.mapLoose n))
        (hf₁ := Category.id_comp _) (hg₁ := Category.id_comp _)
        (hf₂ := (F.map_id c).symm) (hg₂ := (F.map_id d).symm),
      ← Globular.comp_def, ← Globular.comp_def, F.mapUnit_left n]
  rw [Restriction.ofCompanionLeft_cell, Restriction.ofCompanionLeft_cell, F.mapCell_vcomp,
    Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc _ (F.mapComp Cf.loose n)
      (vcomp (F.mapCell (hcomp Cf.counit (cellId n))) (F.mapCell (leftUnitor n)) _ _)
      (f₂₃ := F.map f) (g₂₃ := F.map (𝟙 d)),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp Cf.loose n)
      (F.mapCell (hcomp Cf.counit (cellId n))) (F.mapCell (leftUnitor n))
      (f₁₂ := F.map f) (g₁₂ := F.map (𝟙 d)),
    ← F.mapComp_naturality Cf.counit (cellId n),
    PseudoDoubleCategory.vcomp_assoc (hcomp (F.mapCell Cf.counit) (F.mapCell (cellId n)))
      (F.mapComp (looseId c) n) (F.mapCell (leftUnitor n))
      (f₁₂ := F.map f) (g₁₂ := F.map (𝟙 d)) (f₂₃ := F.map (𝟙 c)) (g₂₃ := F.map (𝟙 d)),
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (F.mapCell Cf.counit) (F.mapCell (cellId n))) _
      (f₁₂ := F.map f) (g₁₂ := F.map (𝟙 d)),
    Globular.whiskerRight_def,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _)
      (hg := by rw [F.map_id, Category.id_comp]) (hh := by rw [F.map_id, Category.id_comp]),
    companionMap_vcomp_counit, F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right,
    PseudoDoubleCategory.interchange (hf := Category.comp_id _)
      (hg := Category.id_comp _) (hh := by rw [F.map_id, Category.id_comp]),
    ← Globular.whiskerRight_def,
    PseudoDoubleCategory.vcomp_assoc (hcomp Cf'.counit (cellId (F.mapLoose n)))
      (Globular.whiskerRight (F.mapUnit c) (F.mapLoose n)) _
      (f₂₃ := F.map (𝟙 c)) (g₂₃ := F.map (𝟙 d))]
  rw [hleft, PseudoDoubleCategory.vcomp_cast_right]

private theorem ofCompanionLeft_lift_vcomp_comparison_aux (F : LaxDoubleFunctor D E) {a c d : D}
    {f : a ⟶ c} (Cf : Companion f) (Cf' : Companion (F.map f)) (n : Loose c d) :
    Globular.comp
        ((Restriction.ofCompanionLeft Cf' (F.mapLoose n)).lift
          (F.mapCell (Restriction.ofCompanionLeft Cf n).cell)
          (Category.id_comp (F.map f)) (by simp))
        (Globular.whiskerRight (companionMap F Cf Cf') (F.mapLoose n)) =
      vcomp (Globular.comp (leftUnitorInv (F.mapLoose (Restriction.ofCompanionLeft Cf n).loose))
          (Globular.whiskerRight (F.mapUnit a)
            (F.mapLoose (Restriction.ofCompanionLeft Cf n).loose)))
        (hcomp (F.mapCell Cf.unit) (F.mapCell (Restriction.ofCompanionLeft Cf n).cell))
        (by simp) (by simp) := by
  refine (congrArg (Globular.comp · (Globular.whiskerRight (companionMap F Cf Cf')
      (F.mapLoose n)))
    (Restriction.ofCompanionLeft_lift Cf' (F.mapLoose n)
      (F.mapCell (Restriction.ofCompanionLeft Cf n).cell)
      (Category.id_comp (F.map f)) (by simp))).trans ?_
  rw [Globular.comp_def, Globular.whiskerRight_def,
    PseudoDoubleCategory.vcomp_assoc
      (leftUnitorInv (F.mapLoose (Restriction.ofCompanionLeft Cf n).loose)) _
      (hcomp (companionMap F Cf Cf') (cellId (F.mapLoose n)))
      (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj d)) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := F.map (𝟙 d)),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id (F.map f))
      (hh := Category.comp_id (F.map (𝟙 d))),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.id_vcomp, unit_vcomp_companionMap]
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp (F.mapCell (Restriction.ofCompanionLeft Cf n).cell)]
  rw [PseudoDoubleCategory.interchange (hf := by rw [F.map_id, Category.id_comp])
      (hg := Category.id_comp (F.map f)) (hh := Category.id_comp (F.map (𝟙 d))),
    ← Globular.whiskerRight_def,
    ← PseudoDoubleCategory.vcomp_assoc
      (leftUnitorInv (F.mapLoose (Restriction.ofCompanionLeft Cf n).loose))
      (Globular.whiskerRight (F.mapUnit a)
        (F.mapLoose (Restriction.ofCompanionLeft Cf n).loose)) _
      (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj d)) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := F.map (𝟙 d)),
    ← Globular.comp_def]

private theorem ofCompanionLeft_lift_vcomp_comparison_h2 (F : LaxDoubleFunctor D E) {a c d : D}
    {f : a ⟶ c} (Cf : Companion f) (n : Loose c d) :
    vcomp (F.mapGlobular (leftUnitorInv (Restriction.ofCompanionLeft Cf n).loose))
        (F.mapCell (hcomp Cf.unit (Restriction.ofCompanionLeft Cf n).cell))
        (by simp : 𝟙 (F.obj a) ≫ F.map (𝟙 a) = 𝟙 (F.obj a))
        (by simp : 𝟙 (F.obj d) ≫ F.map (𝟙 d) = 𝟙 (F.obj d)) =
      cellId (F.mapLoose (Restriction.ofCompanionLeft Cf n).loose) := by
  let R_D := Restriction.ofCompanionLeft Cf n
  have hself : vcomp (leftUnitorInv R_D.loose) (hcomp Cf.unit R_D.cell)
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) = cellId R_D.loose := by
    have hl : R_D.lift R_D.cell (Category.id_comp f) (Category.comp_id (𝟙 d)) =
        vcomp (leftUnitorInv R_D.loose) (hcomp Cf.unit R_D.cell)
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) := by
      rw [Restriction.ofCompanionLeft_lift, PseudoDoubleCategory.unitCell_id,
        PseudoDoubleCategory.id_vcomp]
    exact hl.symm.trans (Restriction.lift_self R_D)
  have hfc : vcomp (F.mapCell (leftUnitorInv R_D.loose)) (F.mapCell (hcomp Cf.unit R_D.cell))
      (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.id_comp]) =
      F.mapCell (cellId R_D.loose) :=
    (F.mapCell_vcomp _ _ _ _).symm.trans (congrArg F.mapCell hself)
  have hfc' := congrArg (Cell.cast · (F.map_id a) (F.map_id d)) hfc
  rw [PseudoDoubleCategory.cast_vcomp] at hfc'
  rw [PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_left]
  exact hfc'.trans ((PrelaxDoubleFunctor.mapGlobular_def F.toPrelaxDoubleFunctor
    (cellId R_D.loose)).symm.trans (F.mapGlobular_cellId R_D.loose))

private theorem ofCompanionLeft_lift_vcomp_comparison (F : LaxDoubleFunctor D E) {a c d : D}
    {f : a ⟶ c} (Cf : Companion f) (Cf' : Companion (F.map f)) (n : Loose c d) :
    Globular.comp
        ((Restriction.ofCompanionLeft Cf' (F.mapLoose n)).lift
          (F.mapCell (Restriction.ofCompanionLeft Cf n).cell)
          (Category.id_comp (F.map f)) (by simp))
        (Globular.comp (Globular.whiskerRight (companionMap F Cf Cf') (F.mapLoose n))
          (F.mapComp Cf.loose n)) =
      cellId (F.mapLoose (Restriction.ofCompanionLeft Cf n).loose) := by
  refine (Globular.comp_assoc _ _ _).symm.trans
    ((congrArg (Globular.comp · (F.mapComp Cf.loose n))
      (ofCompanionLeft_lift_vcomp_comparison_aux F Cf Cf' n)).trans ?_)
  let R_D := Restriction.ofCompanionLeft Cf n
  have h1 : vcomp
      (vcomp (Globular.comp (leftUnitorInv (F.mapLoose R_D.loose))
          (Globular.whiskerRight (F.mapUnit a) (F.mapLoose R_D.loose)))
        (hcomp (F.mapCell Cf.unit) (F.mapCell R_D.cell))
        (by simp : 𝟙 (F.obj a) ≫ F.map (𝟙 a) = 𝟙 (F.obj a))
        (by simp : 𝟙 (F.obj d) ≫ F.map (𝟙 d) = 𝟙 (F.obj d)))
      (F.mapComp Cf.loose n)
      (Category.id_comp (𝟙 (F.obj a)))
      (Category.id_comp (𝟙 (F.obj d))) =
      vcomp (F.mapGlobular (leftUnitorInv R_D.loose))
        (F.mapCell (hcomp Cf.unit R_D.cell))
        (by simp : 𝟙 (F.obj a) ≫ F.map (𝟙 a) = 𝟙 (F.obj a))
        (by simp : 𝟙 (F.obj d) ≫ F.map (𝟙 d) = 𝟙 (F.obj d)) := by
    rw [PseudoDoubleCategory.vcomp_assoc _ (hcomp (F.mapCell Cf.unit) (F.mapCell R_D.cell))
        (F.mapComp Cf.loose n)
        (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj d))
        (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map (𝟙 d)),
      F.mapComp_naturality,
      ← PseudoDoubleCategory.vcomp_assoc _ (F.mapComp (looseId a) R_D.loose)
        (F.mapCell (hcomp Cf.unit R_D.cell))
        (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj d)) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map (𝟙 d)),
      Globular.comp_def,
      PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.mapLoose R_D.loose))
        (Globular.whiskerRight (F.mapUnit a) (F.mapLoose R_D.loose))
        (F.mapComp (looseId a) R_D.loose)
        (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj d)) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj d)),
      ← Globular.comp_def, ← Globular.comp_def, ← mapGlobular_leftUnitorInv]
  refine (Globular.comp_def _ _).trans ?_
  exact h1.trans (ofCompanionLeft_lift_vcomp_comparison_h2 F Cf n)

private theorem isCartesianCell_mapCell_ofCompanionLeft (F : LaxDoubleFunctor D E) {a c d : D}
    {f : a ⟶ c} (Cf : Companion f) (Cf' : Companion (F.map f)) (n : Loose c d) :
    IsCartesianCell (F.mapCell (Restriction.ofCompanionLeft Cf n).cell) := by
  let R_D := Restriction.ofCompanionLeft Cf n
  let R_E := Restriction.ofCompanionLeft Cf' (F.mapLoose n)
  let φ : Globular R_E.loose (F.mapLoose R_D.loose) :=
    Globular.comp (Globular.whiskerRight (companionMap F Cf Cf') (F.mapLoose n))
      (F.mapComp Cf.loose n)
  let ψ : Globular (F.mapLoose R_D.loose) R_E.loose :=
    R_E.lift (F.mapCell R_D.cell) (Category.id_comp (F.map f)) (by simp)
  have hφψ : Globular.comp φ ψ = cellId R_E.loose := by
    refine IsCartesianCell.vcomp_ext R_E.cell (Category.id_comp (F.map f))
      (Category.id_comp (𝟙 (F.obj d))) ?_
    have hc : vcomp φ (F.mapCell R_D.cell) (Category.id_comp (F.map f)) (by simp) =
        R_E.cell := ofCompanionLeft_comparison_vcomp F Cf Cf' n
    rw [Globular.comp_def,
      PseudoDoubleCategory.vcomp_assoc φ ψ R_E.cell
        (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj d))
        (hf₂₃ := Category.id_comp (F.map f)) (hg₂₃ := by simp)
        (f₂₃ := F.map f) (g₂₃ := F.map (𝟙 d)),
      show vcomp ψ R_E.cell (Category.id_comp (F.map f)) (by simp) = F.mapCell R_D.cell from
        R_E.lift_vcomp (F.mapCell R_D.cell) (Category.id_comp (F.map f)) (by simp),
      hc, PseudoDoubleCategory.id_vcomp]
  let e : GlobularIso (F.mapLoose R_D.loose) R_E.loose :=
    { hom := ψ
      inv := φ
      hom_inv_id := (Globular.comp_def ψ φ).symm.trans
        (ofCompanionLeft_lift_vcomp_comparison F Cf Cf' n)
      inv_hom_id := (Globular.comp_def φ ψ).symm.trans hφψ }
  have hcell : F.mapCell R_D.cell =
      vcomp e.hom R_E.cell (by simp) (by simp) :=
    (R_E.lift_vcomp (F.mapCell R_D.cell) (Category.id_comp (F.map f)) (by simp)).symm
  rw [hcell]
  have : IsIsoCell e.hom := e.isIsoCell
  exact (IsCartesianCell.iso_vcomp_iff e.hom R_E.cell (by simp) (by simp)).mpr R_E.isCartesianCell

private theorem ofConjointRight_comparison_vcomp (F : LaxDoubleFunctor D E) {a b d : D}
    {g : b ⟶ d} (m : Loose a d) (Cg : Conjoint g) (Cg' : Conjoint (F.map g)) :
    vcomp (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (conjointMap F Cg Cg'))
        (F.mapComp m Cg.loose))
      (F.mapCell (Restriction.ofConjointRight m Cg).cell)
      (by rw [F.map_id, Category.id_comp]) (Category.id_comp (F.map g)) =
      (Restriction.ofConjointRight (F.mapLoose m) Cg').cell := by
  have hright : vcomp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit d))
      (vcomp (F.mapComp m (looseId d)) (F.mapCell (rightUnitor m))
        (Category.id_comp (F.map (𝟙 a))) (Category.id_comp (F.map (𝟙 d))))
      (Category.id_comp (F.map (𝟙 a))) (Category.id_comp (F.map (𝟙 d))) =
      Cell.cast (rightUnitor (F.mapLoose m)) (F.map_id a).symm (F.map_id d).symm := by
    rw [F.mapCell_globular (rightUnitor m), PseudoDoubleCategory.vcomp_cast_right,
      ← PseudoDoubleCategory.cast_vcomp (α := F.mapComp m (looseId d))
        (hf₁ := Category.id_comp _) (hg₁ := Category.id_comp _)
        (hf₂ := (F.map_id a).symm) (hg₂ := (F.map_id d).symm),
      PseudoDoubleCategory.vcomp_cast_right,
      ← PseudoDoubleCategory.cast_vcomp
        (α := Globular.whiskerLeft (F.mapLoose m) (F.mapUnit d))
        (hf₁ := Category.id_comp _) (hg₁ := Category.id_comp _)
        (hf₂ := (F.map_id a).symm) (hg₂ := (F.map_id d).symm),
      ← Globular.comp_def, ← Globular.comp_def, F.mapUnit_right m]
  rw [Restriction.ofConjointRight_cell, Restriction.ofConjointRight_cell, F.mapCell_vcomp,
    Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc _ (F.mapComp m Cg.loose)
      (vcomp (F.mapCell (hcomp (cellId m) Cg.counit)) (F.mapCell (rightUnitor m)) _ _)
      (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp m Cg.loose)
      (F.mapCell (hcomp (cellId m) Cg.counit)) (F.mapCell (rightUnitor m))
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map g),
    ← F.mapComp_naturality (cellId m) Cg.counit,
    PseudoDoubleCategory.vcomp_assoc (hcomp (F.mapCell (cellId m)) (F.mapCell Cg.counit))
      (F.mapComp m (looseId d)) (F.mapCell (rightUnitor m))
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map g) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map (𝟙 d)),
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (F.mapCell (cellId m)) (F.mapCell Cg.counit)) _
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map g),
    Globular.whiskerLeft_def,
    ← PseudoDoubleCategory.interchange (hf := by rw [F.map_id, Category.id_comp])
      (hg := by rw [F.map_id, Category.id_comp]) (hh := Category.id_comp _),
    conjointMap_vcomp_counit, F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right,
    PseudoDoubleCategory.interchange (hf := by rw [F.map_id, Category.id_comp])
      (hg := Category.id_comp _) (hh := Category.comp_id _),
    ← Globular.whiskerLeft_def,
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (F.mapLoose m)) Cg'.counit)
      (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit d)) _
      (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map (𝟙 d))]
  rw [hright, PseudoDoubleCategory.vcomp_cast_right]

private theorem ofConjointRight_lift_vcomp_comparison_aux (F : LaxDoubleFunctor D E) {a b d : D}
    {g : b ⟶ d} (m : Loose a d) (Cg : Conjoint g) (Cg' : Conjoint (F.map g)) :
    Globular.comp
        ((Restriction.ofConjointRight (F.mapLoose m) Cg').lift
          (F.mapCell (Restriction.ofConjointRight m Cg).cell)
          (by simp) (Category.id_comp (F.map g)))
        (Globular.whiskerLeft (F.mapLoose m) (conjointMap F Cg Cg')) =
      vcomp (Globular.comp (rightUnitorInv (F.mapLoose (Restriction.ofConjointRight m Cg).loose))
          (Globular.whiskerLeft (F.mapLoose (Restriction.ofConjointRight m Cg).loose)
            (F.mapUnit b)))
        (hcomp (F.mapCell (Restriction.ofConjointRight m Cg).cell) (F.mapCell Cg.unit))
        (by simp) (by simp) := by
  refine (congrArg (Globular.comp ·
      (Globular.whiskerLeft (F.mapLoose m) (conjointMap F Cg Cg')))
    (Restriction.ofConjointRight_lift (F.mapLoose m) Cg'
      (F.mapCell (Restriction.ofConjointRight m Cg).cell)
      (by simp) (Category.id_comp (F.map g)))).trans ?_
  rw [Globular.comp_def, Globular.whiskerLeft_def,
    PseudoDoubleCategory.vcomp_assoc
      (rightUnitorInv (F.mapLoose (Restriction.ofConjointRight m Cg).loose)) _
      (hcomp (cellId (F.mapLoose m)) (conjointMap F Cg Cg'))
      (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj b)) (f₂₃ := F.map (𝟙 a)) (g₂₃ := 𝟙 (F.obj b)),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id (F.map (𝟙 a)))
      (hg := Category.comp_id (F.map g)) (hh := Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.id_vcomp, unit_vcomp_conjointMap]
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp (F.mapCell (Restriction.ofConjointRight m Cg).cell)]
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp (F.map (𝟙 a)))
      (hg := Category.id_comp (F.map g)) (hh := by rw [F.map_id, Category.id_comp]),
    ← Globular.whiskerLeft_def,
    ← PseudoDoubleCategory.vcomp_assoc
      (rightUnitorInv (F.mapLoose (Restriction.ofConjointRight m Cg).loose))
      (Globular.whiskerLeft (F.mapLoose (Restriction.ofConjointRight m Cg).loose) (F.mapUnit b)) _
      (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj b)) (f₂₃ := F.map (𝟙 a)) (g₂₃ := 𝟙 (F.obj b)),
    ← Globular.comp_def]

private theorem ofConjointRight_lift_vcomp_comparison_h2 (F : LaxDoubleFunctor D E) {a b d : D}
    {g : b ⟶ d} (m : Loose a d) (Cg : Conjoint g) :
    vcomp (F.mapGlobular (rightUnitorInv (Restriction.ofConjointRight m Cg).loose))
        (F.mapCell (hcomp (Restriction.ofConjointRight m Cg).cell Cg.unit))
        (by simp : 𝟙 (F.obj a) ≫ F.map (𝟙 a) = 𝟙 (F.obj a))
        (by simp : 𝟙 (F.obj b) ≫ F.map (𝟙 b) = 𝟙 (F.obj b)) =
      cellId (F.mapLoose (Restriction.ofConjointRight m Cg).loose) := by
  let R_D := Restriction.ofConjointRight m Cg
  have hself : vcomp (rightUnitorInv R_D.loose) (hcomp R_D.cell Cg.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) = cellId R_D.loose := by
    have hl : R_D.lift R_D.cell (Category.comp_id (𝟙 a)) (Category.id_comp g) =
        vcomp (rightUnitorInv R_D.loose) (hcomp R_D.cell Cg.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) := by
      rw [Restriction.ofConjointRight_lift, PseudoDoubleCategory.unitCell_id,
        PseudoDoubleCategory.id_vcomp]
    exact hl.symm.trans (Restriction.lift_self R_D)
  have hfc : vcomp (F.mapCell (rightUnitorInv R_D.loose)) (F.mapCell (hcomp R_D.cell Cg.unit))
      (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.id_comp]) =
      F.mapCell (cellId R_D.loose) :=
    (F.mapCell_vcomp _ _ _ _).symm.trans (congrArg F.mapCell hself)
  have hfc' := congrArg (Cell.cast · (F.map_id a) (F.map_id b)) hfc
  rw [PseudoDoubleCategory.cast_vcomp] at hfc'
  rw [PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_left]
  exact hfc'.trans ((PrelaxDoubleFunctor.mapGlobular_def F.toPrelaxDoubleFunctor
    (cellId R_D.loose)).symm.trans (F.mapGlobular_cellId R_D.loose))

private theorem ofConjointRight_lift_vcomp_comparison (F : LaxDoubleFunctor D E) {a b d : D}
    {g : b ⟶ d} (m : Loose a d) (Cg : Conjoint g) (Cg' : Conjoint (F.map g)) :
    Globular.comp
        ((Restriction.ofConjointRight (F.mapLoose m) Cg').lift
          (F.mapCell (Restriction.ofConjointRight m Cg).cell)
          (by simp) (Category.id_comp (F.map g)))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (conjointMap F Cg Cg'))
          (F.mapComp m Cg.loose)) =
      cellId (F.mapLoose (Restriction.ofConjointRight m Cg).loose) := by
  refine (Globular.comp_assoc _ _ _).symm.trans
    ((congrArg (Globular.comp · (F.mapComp m Cg.loose))
      (ofConjointRight_lift_vcomp_comparison_aux F m Cg Cg')).trans ?_)
  let R_D := Restriction.ofConjointRight m Cg
  have h1 : vcomp
      (vcomp (Globular.comp (rightUnitorInv (F.mapLoose R_D.loose))
          (Globular.whiskerLeft (F.mapLoose R_D.loose) (F.mapUnit b)))
        (hcomp (F.mapCell R_D.cell) (F.mapCell Cg.unit))
        (by simp : 𝟙 (F.obj a) ≫ F.map (𝟙 a) = 𝟙 (F.obj a))
        (by simp : 𝟙 (F.obj b) ≫ F.map (𝟙 b) = 𝟙 (F.obj b)))
      (F.mapComp m Cg.loose)
      (Category.id_comp (𝟙 (F.obj a)))
      (Category.id_comp (𝟙 (F.obj b))) =
      vcomp (F.mapGlobular (rightUnitorInv R_D.loose))
        (F.mapCell (hcomp R_D.cell Cg.unit))
        (by simp : 𝟙 (F.obj a) ≫ F.map (𝟙 a) = 𝟙 (F.obj a))
        (by simp : 𝟙 (F.obj b) ≫ F.map (𝟙 b) = 𝟙 (F.obj b)) := by
    rw [PseudoDoubleCategory.vcomp_assoc _ (hcomp (F.mapCell R_D.cell) (F.mapCell Cg.unit))
        (F.mapComp m Cg.loose)
        (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj b))
        (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map (𝟙 b)),
      F.mapComp_naturality,
      ← PseudoDoubleCategory.vcomp_assoc _ (F.mapComp R_D.loose (looseId b))
        (F.mapCell (hcomp R_D.cell Cg.unit))
        (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj b)) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map (𝟙 b)),
      Globular.comp_def,
      PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (F.mapLoose R_D.loose))
        (Globular.whiskerLeft (F.mapLoose R_D.loose) (F.mapUnit b))
        (F.mapComp R_D.loose (looseId b))
        (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj b)) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj b)),
      ← Globular.comp_def, ← Globular.comp_def, ← mapGlobular_rightUnitorInv]
  refine (Globular.comp_def _ _).trans ?_
  exact h1.trans (ofConjointRight_lift_vcomp_comparison_h2 F m Cg)

private theorem isCartesianCell_mapCell_ofConjointRight (F : LaxDoubleFunctor D E) {a b d : D}
    {g : b ⟶ d} (m : Loose a d) (Cg : Conjoint g) (Cg' : Conjoint (F.map g)) :
    IsCartesianCell (F.mapCell (Restriction.ofConjointRight m Cg).cell) := by
  let R_D := Restriction.ofConjointRight m Cg
  let R_E := Restriction.ofConjointRight (F.mapLoose m) Cg'
  let φ : Globular R_E.loose (F.mapLoose R_D.loose) :=
    Globular.comp (Globular.whiskerLeft (F.mapLoose m) (conjointMap F Cg Cg'))
      (F.mapComp m Cg.loose)
  let ψ : Globular (F.mapLoose R_D.loose) R_E.loose :=
    R_E.lift (F.mapCell R_D.cell) (by simp) (Category.id_comp (F.map g))
  have hφψ : Globular.comp φ ψ = cellId R_E.loose := by
    refine IsCartesianCell.vcomp_ext R_E.cell (Category.id_comp (𝟙 (F.obj a)))
      (Category.id_comp (F.map g)) ?_
    have hc : vcomp φ (F.mapCell R_D.cell) (by simp) (Category.id_comp (F.map g)) =
        R_E.cell := ofConjointRight_comparison_vcomp F m Cg Cg'
    rw [Globular.comp_def,
      PseudoDoubleCategory.vcomp_assoc φ ψ R_E.cell
        (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj b))
        (hf₂₃ := by simp) (hg₂₃ := Category.id_comp (F.map g))
        (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g),
      show vcomp ψ R_E.cell (by simp) (Category.id_comp (F.map g)) = F.mapCell R_D.cell from
        R_E.lift_vcomp (F.mapCell R_D.cell) (by simp) (Category.id_comp (F.map g)),
      hc, PseudoDoubleCategory.id_vcomp]
  let e : GlobularIso (F.mapLoose R_D.loose) R_E.loose :=
    { hom := ψ
      inv := φ
      hom_inv_id := (Globular.comp_def ψ φ).symm.trans
        (ofConjointRight_lift_vcomp_comparison F m Cg Cg')
      inv_hom_id := (Globular.comp_def φ ψ).symm.trans hφψ }
  have hcell : F.mapCell R_D.cell =
      vcomp e.hom R_E.cell (by simp) (by simp) :=
    (R_E.lift_vcomp (F.mapCell R_D.cell) (by simp) (Category.id_comp (F.map g))).symm
  rw [hcell]
  have : IsIsoCell e.hom := e.isIsoCell
  exact (IsCartesianCell.iso_vcomp_iff e.hom R_E.cell (by simp) (by simp)).mpr R_E.isCartesianCell

private theorem isCartesianCell_vcomp' {D : Type u₁} [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g') (hα : IsCartesianCell α) (hβ : IsCartesianCell β)
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') : IsCartesianCell (vcomp α β hf hg) :=
  @isCartesianCell_vcomp_of_eq D _ _ a b c d e e' m n p f g f' g' f'' g'' α β hα hβ hf hg

private theorem eqToIso_restrict_hom_vcomp_restrictCell [IsEquipment D] {a b c d : D}
    {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d} (hf : f₁ = f₂) (hg : g₁ = g₂) (n : Loose c d) :
    vcomp (GlobularIso.eqToIso (by rw [hf, hg])).hom (IsEquipment.restrictCell f₂ n g₂)
        (by rw [Iso.refl_hom, Category.id_comp, hf])
        (by rw [Iso.refl_hom, Category.id_comp, hg]) =
      IsEquipment.restrictCell f₁ n g₁ := by
  subst hf hg
  simp [GlobularIso.eqToIso_rfl]

end Helpers

section Preservation

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A lax double functor sends any cartesian cell whose frames admit companions/conjoints in both
source and target to a cartesian cell, without requiring normality. -/
theorem isCartesianCell_mapCell_of_companion_of_conjoint (F : LaxDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (Cf : Companion f) (Cg : Conjoint g) (Cf' : Companion (F.map f)) (Cg' : Conjoint (F.map g))
    (α : Cell m n f g) [IsCartesianCell α] : IsCartesianCell (F.mapCell α) := by
  have hc1 : IsCartesianCell (F.mapCell (Restriction.ofCompanionLeft Cf n).cell) :=
    isCartesianCell_mapCell_ofCompanionLeft F Cf Cf' n
  have hc2 : IsCartesianCell (F.mapCell (Restriction.ofConjointRight (Cf.loose ⊙ n) Cg).cell) :=
    isCartesianCell_mapCell_ofConjointRight F (Cf.loose ⊙ n) Cg Cg'
  have hcc : F.mapCell (Restriction.ofCompanionConjoint Cf n Cg).cell =
      vcomp (F.mapCell (Restriction.ofConjointRight (Cf.loose ⊙ n) Cg).cell)
        (F.mapCell (Restriction.ofCompanionLeft Cf n).cell)
        (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.comp_id]) :=
    F.mapCell_vcomp (Restriction.ofConjointRight (Cf.loose ⊙ n) Cg).cell
      (Restriction.ofCompanionLeft Cf n).cell (Category.id_comp f) (Category.comp_id g)
  have hc : IsCartesianCell (F.mapCell (Restriction.ofCompanionConjoint Cf n Cg).cell) := by
    rw [hcc]
    exact isCartesianCell_vcomp' _ _ hc2 hc1 _ _
  let e := (Restriction.ofIsCartesianCell α).uniqueUpToIso (Restriction.ofCompanionConjoint Cf n Cg)
  have hα : α = vcomp e.hom (Restriction.ofCompanionConjoint Cf n Cg).cell
      (Category.id_comp f) (Category.id_comp g) :=
    (Restriction.uniqueUpToIso_hom_vcomp_cell (Restriction.ofIsCartesianCell α)
      (Restriction.ofCompanionConjoint Cf n Cg)).symm
  have hα' : F.mapCell α = vcomp (F.mapCell e.hom)
      (F.mapCell (Restriction.ofCompanionConjoint Cf n Cg).cell) (by simp) (by simp) :=
    (congrArg F.mapCell hα).trans (F.mapCell_vcomp _ _ _ _)
  rw [hα']
  have : IsIsoCell (F.mapCell e.hom) := F.isIsoCell_mapCell e.hom
  exact (IsCartesianCell.iso_vcomp_iff (F.mapCell e.hom)
    (F.mapCell (Restriction.ofCompanionConjoint Cf n Cg).cell) (by simp) (by simp)).mpr hc

/-- A lax double functor between equipments preserves cartesian cells. -/
instance isCartesianCell_mapCell [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsCartesianCell α] : IsCartesianCell (F.mapCell α) :=
  F.isCartesianCell_mapCell_of_companion_of_conjoint
    (Companion.choose f) (Conjoint.choose g)
    (Companion.choose (F.map f)) (Conjoint.choose (F.map g)) α

/-- Image of a restriction under a lax double functor between equipments. Exposed so `loose` and
`cell` retain their definitional types. -/
@[expose]
noncomputable def mapRestriction [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d} (R : Restriction f n g) :
    Restriction (F.map f) (F.mapLoose n) (F.map g) :=
  Restriction.ofIsCartesianCell (F.mapCell R.cell)

@[simp]
theorem mapRestriction_loose [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d} (R : Restriction f n g) :
    (F.mapRestriction R).loose = F.mapLoose R.loose := (rfl)

@[simp]
theorem mapRestriction_cell [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d} (R : Restriction f n g) :
    (F.mapRestriction R).cell = F.mapCell R.cell := (rfl)

/-- A lax double functor between equipments sends strongly cartesian morphisms for `srcTgt D` to
strongly cartesian morphisms for `srcTgt E`. -/
instance isStronglyCartesian_mapLooseArrow_map [IsEquipment D] [IsEquipment E]
    (F : LaxDoubleFunctor D E) {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D}
    (u : R ⟶ S) (φ : X ⟶ Y) [h : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
  rcases R with ⟨r₁, r₂⟩
  rcases S with ⟨s₁, s₂⟩
  rcases u with ⟨u₁, u₂⟩
  rcases X with ⟨a, b, m⟩
  rcases Y with ⟨c, d, n⟩
  rcases φ with ⟨f, g, α⟩
  have hl := h.toIsHomLift
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj
    (IsHomLift.domain_eq (PseudoDoubleCategory.srcTgt D) (u₁, u₂)
      (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj
    (IsHomLift.codomain_eq (PseudoDoubleCategory.srcTgt D) (u₁, u₂)
      (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩))
  obtain ⟨rfl, rfl⟩ := (LooseArrow.isHomLift_srcTgt_iff u₁ u₂
    (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩)).mp hl
  have : IsCartesianCell α :=
    (isCartesianCell_iff_isStronglyCartesian α).mpr h
  exact IsCartesianCell.isStronglyCartesian (F.mapCell α)

end Preservation

section RestrictIso

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  [IsEquipment D] [IsEquipment E] [IsEquipment K]

/-- Canonical globular isomorphism comparing `F.mapLoose (IsEquipment.restrict f n g)` with
`IsEquipment.restrict (F.map f) (F.mapLoose n) (F.map g)`. -/
noncomputable def restrictIso (F : LaxDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    GlobularIso (F.mapLoose (IsEquipment.restrict f n g))
      (IsEquipment.restrict (F.map f) (F.mapLoose n) (F.map g)) :=
  (Restriction.ofIsCartesianCell (F.mapCell (IsEquipment.restrictCell f n g))).uniqueUpToIso
    (Restriction.ofIsCartesianCell (IsEquipment.restrictCell (F.map f) (F.mapLoose n) (F.map g)))

@[simp]
theorem restrictIso_hom_vcomp_restrictCell (F : LaxDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    vcomp (F.restrictIso f n g).hom
        (IsEquipment.restrictCell (F.map f) (F.mapLoose n) (F.map g))
        (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) =
      F.mapCell (IsEquipment.restrictCell f n g) :=
  Restriction.uniqueUpToIso_hom_vcomp_cell _ _

@[simp]
theorem restrictIso_inv_vcomp_mapCell (F : LaxDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    vcomp (F.restrictIso f n g).inv (F.mapCell (IsEquipment.restrictCell f n g))
        (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) =
      IsEquipment.restrictCell (F.map f) (F.mapLoose n) (F.map g) :=
  Restriction.uniqueUpToIso_inv_vcomp_cell _ _

private theorem restrictIso_hom_vcomp_restrictCell_cast (F : LaxDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) {f' : F.obj a ⟶ F.obj c} {g' : F.obj b ⟶ F.obj d}
    (hf : 𝟙 (F.obj a) ≫ F.map f = f') (hg : 𝟙 (F.obj b) ≫ F.map g = g') :
    vcomp (F.restrictIso f n g).hom
        (IsEquipment.restrictCell (F.map f) (F.mapLoose n) (F.map g)) hf hg =
      (F.mapCell (IsEquipment.restrictCell f n g)).cast
        (by rw [← hf, Category.id_comp]) (by rw [← hg, Category.id_comp]) := by
  have hf' : F.map f = f' := by rw [← hf, Category.id_comp]
  have hg' : F.map g = g' := by rw [← hg, Category.id_comp]
  subst hf' hg'
  simp

/-- Naturality of `restrictIso` with respect to globular cells. -/
theorem restrictIso_naturality (F : LaxDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (g : b ⟶ d) {n n' : Loose c d} (α : Globular n n') :
    Globular.comp (F.mapGlobular (IsEquipment.restrictMap f g α)) (F.restrictIso f n' g).hom =
      Globular.comp (F.restrictIso f n g).hom
        (IsEquipment.restrictMap (F.map f) (F.map g) (F.mapGlobular α)) := by
  refine IsCartesianCell.vcomp_ext
    (IsEquipment.restrictCell (F.map f) (F.mapLoose n') (F.map g))
    (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) ?_
  rw [Globular.comp_def, Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := F.map f) (g₂₃ := F.map g),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := F.map f) (g₂₃ := F.map g),
    restrictIso_hom_vcomp_restrictCell, IsEquipment.restrictMap_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_assoc (F.restrictIso f n g).hom _ (F.mapGlobular α)
      (f₁₂ := F.map f) (g₁₂ := F.map g),
    restrictIso_hom_vcomp_restrictCell]
  simp only [PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_cast_right]
  rw [← F.mapCell_vcomp (hf := Category.id_comp f) (hg := Category.id_comp g),
    IsEquipment.restrictMap_vcomp_restrictCell, F.mapCell_vcomp]

/-- Compatibility of `restrictIso` with `IsEquipment.restrictCompIso` for composable frames. -/
theorem restrictIso_comp (F : LaxDoubleFunctor D E) {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (n : Loose c d) (k : b' ⟶ b) (g : b ⟶ d) :
    Globular.comp (F.mapGlobular (IsEquipment.restrictCompIso h f n k g).hom)
        (Globular.comp (F.restrictIso h (IsEquipment.restrict f n g) k).hom
          (IsEquipment.restrictMap (F.map h) (F.map k) (F.restrictIso f n g).hom)) =
      Globular.comp (F.restrictIso (h ≫ f) n (k ≫ g)).hom
        (Globular.comp (GlobularIso.eqToIso (by rw [F.map_comp, F.map_comp])).hom
          (IsEquipment.restrictCompIso (F.map h) (F.map f) (F.mapLoose n)
            (F.map k) (F.map g)).hom) := by
  have hcart : IsCartesianCell
      (vcomp (IsEquipment.restrictCell (F.map h) (IsEquipment.restrict (F.map f) (F.mapLoose n)
        (F.map g)) (F.map k)) (IsEquipment.restrictCell (F.map f) (F.mapLoose n) (F.map g))
        rfl rfl) :=
    isCartesianCell_vcomp _ _
  refine IsCartesianCell.vcomp_ext
    (vcomp (IsEquipment.restrictCell (F.map h) (IsEquipment.restrict (F.map f) (F.mapLoose n)
      (F.map g)) (F.map k)) (IsEquipment.restrictCell (F.map f) (F.mapLoose n) (F.map g))
      rfl rfl)
    (Category.id_comp (F.map h ≫ F.map f))
    (Category.id_comp (F.map k ≫ F.map g)) ?_
  rw [Globular.comp_def, Globular.comp_def, Globular.comp_def, Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := F.map h ≫ F.map f) (g₂₃ := F.map k ≫ F.map g),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := F.map h ≫ F.map f) (g₂₃ := F.map k ≫ F.map g),
    PseudoDoubleCategory.vcomp_assoc (F.restrictIso (h ≫ f) n (k ≫ g)).hom _ _
      (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (f₂₃ := F.map (h ≫ f)) (g₂₃ := F.map (k ≫ g)),
    PseudoDoubleCategory.vcomp_assoc _
      (IsEquipment.restrictCompIso (F.map h) (F.map f) (F.mapLoose n) (F.map k) (F.map g)).hom
      _ (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (f₂₃ := F.map h ≫ F.map f) (g₂₃ := F.map k ≫ F.map g),
    IsEquipment.restrictCompIso_hom_vcomp,
    eqToIso_restrict_hom_vcomp_restrictCell (F.map_comp h f) (F.map_comp k g),
    restrictIso_hom_vcomp_restrictCell_cast,
    ← PseudoDoubleCategory.vcomp_assoc (IsEquipment.restrictMap _ _ _)
      (IsEquipment.restrictCell (F.map h) _ (F.map k))
      (IsEquipment.restrictCell (F.map f) _ (F.map g)) (f₁₂ := F.map h) (g₁₂ := F.map k),
    IsEquipment.restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc (IsEquipment.restrictCell (F.map h) _ (F.map k))
      (F.restrictIso f n g).hom (IsEquipment.restrictCell (F.map f) _ (F.map g))
      (f₂₃ := F.map f) (g₂₃ := F.map g),
    restrictIso_hom_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_assoc (F.restrictIso h (IsEquipment.restrict f n g) k).hom
      (IsEquipment.restrictCell (F.map h) _ (F.map k)) _
      (f₁₂ := F.map h) (g₁₂ := F.map k),
    restrictIso_hom_vcomp_restrictCell]
  have hl : vcomp (F.mapCell (IsEquipment.restrictCell h (IsEquipment.restrict f n g) k))
      (F.mapCell (IsEquipment.restrictCell f n g)) rfl rfl =
      (F.mapCell (vcomp (IsEquipment.restrictCell h (IsEquipment.restrict f n g) k)
        (IsEquipment.restrictCell f n g) rfl rfl)).cast
        (F.map_comp h f) (F.map_comp k g) := by
    rw [F.mapCell_vcomp, PseudoDoubleCategory.cast_vcomp]
  have h0 := congrArg (Cell.cast · (F.map_comp h f) (F.map_comp k g))
    (congrArg F.mapCell (IsEquipment.restrictCompIso_hom_vcomp h f n k g))
  rw [F.mapCell_vcomp, PseudoDoubleCategory.cast_vcomp] at h0
  rw [hl, PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_cast_right]
  exact h0

/-- Compatibility of `restrictIso` with `IsEquipment.restrictLooseCompIso` and `F.mapComp`. -/
theorem restrictIso_looseComp (F : LaxDoubleFunctor D E) {a b c d e : D}
    (f : a ⟶ c) (m : Loose c e) (n : Loose e d) (g : b ⟶ d) :
    Globular.comp (F.mapComp (IsEquipment.restrict f m (𝟙 e)) (IsEquipment.restrict (𝟙 e) n g))
        (Globular.comp (F.mapGlobular (IsEquipment.restrictLooseCompIso f m n g).inv)
          (F.restrictIso f (m ⊙ n) g).hom) =
      Globular.comp
        (hcomp
          (Globular.comp (F.restrictIso f m (𝟙 e)).hom
            (GlobularIso.eqToIso (by rw [F.map_id])).hom)
          (Globular.comp (F.restrictIso (𝟙 e) n g).hom
            (GlobularIso.eqToIso (by rw [F.map_id])).hom))
        (Globular.comp
          (IsEquipment.restrictLooseCompIso (F.map f) (F.mapLoose m) (F.mapLoose n)
            (F.map g)).inv
          (IsEquipment.restrictMap (F.map f) (F.map g) (F.mapComp m n))) := by
  refine IsCartesianCell.vcomp_ext
    (IsEquipment.restrictCell (F.map f) (F.mapLoose (m ⊙ n)) (F.map g))
    (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) ?_
  rw [Globular.comp_def, Globular.comp_def, Globular.comp_def, Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := F.map f) (g₂₃ := F.map g),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := F.map f) (g₂₃ := F.map g),
    restrictIso_hom_vcomp_restrictCell,
    PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_left,
    ← F.mapCell_vcomp (hf := Category.id_comp f) (hg := Category.id_comp g),
    IsEquipment.restrictLooseCompIso_inv_vcomp_restrictCell,
    Globular.comp_def, Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc (hcomp _ _)
      (vcomp (IsEquipment.restrictLooseCompIso _ _ _ _).inv (IsEquipment.restrictMap _ _ _) _ _)
      (IsEquipment.restrictCell (F.map f) (F.mapLoose (m ⊙ n)) (F.map g))
      (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (f₂₃ := F.map f) (g₂₃ := F.map g),
    PseudoDoubleCategory.vcomp_assoc (IsEquipment.restrictLooseCompIso _ _ _ _).inv
      (IsEquipment.restrictMap _ _ _) (IsEquipment.restrictCell _ _ _)
      (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (f₂₃ := F.map f) (g₂₃ := F.map g),
    IsEquipment.restrictMap_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_assoc (IsEquipment.restrictLooseCompIso _ _ _ _).inv
      (IsEquipment.restrictCell (F.map f) (F.mapLoose m ⊙ F.mapLoose n) (F.map g))
      (F.mapComp m n) (f₁₂ := F.map f) (g₁₂ := F.map g),
    IsEquipment.restrictLooseCompIso_inv_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp _ _) (hcomp _ _) (F.mapComp m n)
      (f₁₂ := F.map f) (g₁₂ := F.map g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (F.map f))
      (hg := Category.id_comp (𝟙 (F.obj e))) (hh := Category.id_comp (F.map g)),
    PseudoDoubleCategory.vcomp_assoc (F.restrictIso f m (𝟙 e)).hom _ _
      (f₂₃ := F.map f) (g₂₃ := F.map (𝟙 e)),
    PseudoDoubleCategory.vcomp_assoc (F.restrictIso (𝟙 e) n g).hom _ _
      (f₂₃ := F.map (𝟙 e)) (g₂₃ := F.map g),
    eqToIso_restrict_hom_vcomp_restrictCell rfl (F.map_id e),
    eqToIso_restrict_hom_vcomp_restrictCell (F.map_id e) rfl,
    restrictIso_hom_vcomp_restrictCell_cast,
    restrictIso_hom_vcomp_restrictCell_cast,
    PseudoDoubleCategory.hcomp_cast, PseudoDoubleCategory.vcomp_cast_left]
  exact (F.mapComp_naturality (IsEquipment.restrictCell f m (𝟙 e))
    (IsEquipment.restrictCell (𝟙 e) n g)).symm

@[simp]
theorem id_restrictIso (D : Type u₁) [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] [IsEquipment D] {a b c d : D}
    (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    (LaxDoubleFunctor.id D).restrictIso f n g = CellIso.refl (IsEquipment.restrict f n g) := by
  refine CellIso.ext_hom (IsCartesianCell.vcomp_ext (IsEquipment.restrictCell f n g)
    (Category.id_comp f) (Category.id_comp g) ?_)
  dsimp only [id, PrelaxDoubleFunctor.id, Functor.id]
  rw [restrictIso_hom_vcomp_restrictCell]
  simp

theorem comp_restrictIso_hom (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    ((F.comp G).restrictIso f n g).hom =
      Globular.comp (G.mapGlobular (F.restrictIso f n g).hom)
        (G.restrictIso (F.map f) (F.mapLoose n) (F.map g)).hom := by
  refine IsCartesianCell.vcomp_ext
    (IsEquipment.restrictCell (G.map (F.map f)) (G.mapLoose (F.mapLoose n)) (G.map (F.map g)))
    (Category.id_comp (G.map (F.map f))) (Category.id_comp (G.map (F.map g))) ?_
  have hl : vcomp ((F.comp G).restrictIso f n g).hom
      (IsEquipment.restrictCell ((F.comp G).map f) ((F.comp G).mapLoose n) ((F.comp G).map g))
      (Category.id_comp _) (Category.id_comp _) =
      (F.comp G).mapCell (IsEquipment.restrictCell f n g) :=
    restrictIso_hom_vcomp_restrictCell (F.comp G) f n g
  have hr : vcomp (Globular.comp (G.mapGlobular (F.restrictIso f n g).hom)
        (G.restrictIso (F.map f) (F.mapLoose n) (F.map g)).hom)
      (IsEquipment.restrictCell (G.map (F.map f)) (G.mapLoose (F.mapLoose n)) (G.map (F.map g)))
      (Category.id_comp (G.map (F.map f))) (Category.id_comp (G.map (F.map g))) =
      G.mapCell (F.mapCell (IsEquipment.restrictCell f n g)) := by
    rw [Globular.comp_def,
      PseudoDoubleCategory.vcomp_assoc (G.mapGlobular (F.restrictIso f n g).hom)
        (G.restrictIso (F.map f) (F.mapLoose n) (F.map g)).hom
        (IsEquipment.restrictCell (G.map (F.map f)) (G.mapLoose (F.mapLoose n)) (G.map (F.map g)))
        (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (F.map g)),
      restrictIso_hom_vcomp_restrictCell, PrelaxDoubleFunctor.mapGlobular_def,
      PseudoDoubleCategory.vcomp_cast_left,
      ← G.mapCell_vcomp (hf := Category.id_comp (F.map f)) (hg := Category.id_comp (F.map g)),
      restrictIso_hom_vcomp_restrictCell]
  exact hl.trans hr.symm

end RestrictIso

end TauCeti.LaxDoubleFunctor
