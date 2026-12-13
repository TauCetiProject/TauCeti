/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp

/-!
# Preservation of opcartesian cells under oplax double functors

Every oplax double functor between equipments sends opcartesian cells to opcartesian cells, without
requiring normality, and induces canonical extension comparisons and a morphism of opfibrations
`mapLooseArrow`. The preservation theorem is proved directly without appealing to tight-opposite
duality on double functors.

## Main declarations

* `TauCeti.OplaxDoubleFunctor.isOpcartesianCell_mapCell_of_conjoint_of_companion` and
  `TauCeti.OplaxDoubleFunctor.isOpcartesianCell_mapCell`: an oplax double functor sends
  opcartesian cells to opcartesian cells.
* `TauCeti.OplaxDoubleFunctor.mapExtension`: image of an extension under an oplax double functor
  between equipments.
* `TauCeti.OplaxDoubleFunctor.isStronglyCocartesian_mapLooseArrow_map` and
  `TauCeti.OplaxDoubleFunctor.isStronglyCartesian_mapLooseArrow_op_map`: the induced functor on
  loose-arrow categories preserves strongly cocartesian morphisms for `srcTgt` (equivalently
  strongly cartesian morphisms for `(srcTgt).op`).
* `TauCeti.OplaxDoubleFunctor.extendIso`: canonical natural globular isomorphism comparing
  `F.mapLoose (IsEquipment.extend f m g)` with `IsEquipment.extend (F.map f) (F.mapLoose m)
  (F.map g)`, together with compatibility with tight composition (`extendIso_comp`), loose
  composition (`extendIso_looseComp`), and identity/composition of oplax double functors
  (`id_extendIso`, `comp_extendIso_hom`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 6.8 (Proposition 6.4 in the published version).
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti.OplaxDoubleFunctor

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section Helpers

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

private theorem unit_vcomp_conjointMap_whiskerRight (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ c} (Cf : Conjoint f) (Cf' : Conjoint (F.map f)) (m : Loose a b) :
    vcomp (hcomp (F.mapCell Cf.unit) (F.mapCell (cellId m)))
        (Globular.whiskerRight (conjointMap F Cf Cf') (F.mapLoose m))
        (Category.comp_id (F.map f)) (Category.comp_id (F.map (𝟙 b))) =
      vcomp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m))
        (hcomp Cf'.unit (cellId (F.mapLoose m)))
        (Category.id_comp (F.map f)) (by simp : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = F.map (𝟙 b)) := by
  rw [Globular.whiskerRight_def,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id _)
      (hg := by rw [F.map_id, Category.comp_id]) (hh := by simp),
    unit_vcomp_conjointMap, F.mapCell_id, PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.interchange (hf := Category.id_comp _)
      (hg := Category.comp_id _) (hh := by simp),
    ← Globular.whiskerRight_def]

private theorem ofConjointLeft_comparison_vcomp (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ c} (Cf : Conjoint f) (Cf' : Conjoint (F.map f)) (m : Loose a b) :
    vcomp (F.mapCell (Extension.ofConjointLeft Cf m).cell)
        (Globular.comp (F.mapComp Cf.loose m)
          (Globular.whiskerRight (conjointMap F Cf Cf') (F.mapLoose m)))
        (Category.comp_id (F.map f)) (by rw [F.map_id, Category.comp_id]) =
      (Extension.ofConjointLeft Cf' (F.mapLoose m)).cell := by
  have hcell : F.mapCell (Extension.ofConjointLeft Cf m).cell =
      vcomp (F.mapCell (leftUnitorInv m)) (F.mapCell (hcomp Cf.unit (cellId m)))
        (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.id_comp]) :=
    F.mapCell_vcomp (leftUnitorInv m) (hcomp Cf.unit (cellId m))
      (Category.id_comp f) (Category.id_comp (𝟙 b))
  have h0 : vcomp (F.mapCell (Extension.ofConjointLeft Cf m).cell)
      (Globular.comp (F.mapComp Cf.loose m)
        (Globular.whiskerRight (conjointMap F Cf Cf') (F.mapLoose m)))
      (Category.comp_id (F.map f)) (by rw [F.map_id, Category.comp_id]) =
      vcomp (vcomp (F.mapCell (leftUnitorInv m)) (F.mapCell (hcomp Cf.unit (cellId m)))
          (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.id_comp]))
        (Globular.comp (F.mapComp Cf.loose m)
          (Globular.whiskerRight (conjointMap F Cf Cf') (F.mapLoose m)))
        (Category.comp_id (F.map f)) (by rw [F.map_id, Category.comp_id]) := by
    rw [hcell]
    rfl
  refine h0.trans ?_
  rw [Extension.ofConjointLeft_cell, Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell (leftUnitorInv m))
      (F.mapCell (hcomp Cf.unit (cellId m))) _
      (f₂₃ := F.map f) (g₂₃ := F.map (𝟙 b)),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (hcomp Cf.unit (cellId m)))
      (F.mapComp Cf.loose m) _
      (f₁₂ := F.map f) (g₁₂ := F.map (𝟙 b)),
    F.mapComp_naturality Cf.unit (cellId m),
    PseudoDoubleCategory.vcomp_assoc (F.mapComp (looseId a) m)
      (hcomp (F.mapCell Cf.unit) (F.mapCell (cellId m))) _
      (f₁₂ := F.map f) (g₁₂ := F.map (𝟙 b)) (f₂₃ := F.map f) (g₂₃ := F.map (𝟙 b)),
    unit_vcomp_conjointMap_whiskerRight,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp (looseId a) m)
      (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m)) _
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b)),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (leftUnitorInv m))
      (vcomp (F.mapComp (looseId a) m)
        (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m)) _ _)
      (hcomp Cf'.unit (cellId (F.mapLoose m)))
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b)),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (leftUnitorInv m))
      (F.mapComp (looseId a) m) (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m))
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b))
      (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map (𝟙 b)),
    mapCell_leftUnitorInv_vcomp_mapUnit, PseudoDoubleCategory.vcomp_cast_left]

private theorem ofConjointLeft_comparison_vcomp_desc_aux (F : OplaxDoubleFunctor D E)
    {a b c : D} {f : a ⟶ c} (Cf : Conjoint f) (Cf' : Conjoint (F.map f)) (m : Loose a b) :
    Globular.comp (Globular.whiskerRight (conjointMap F Cf Cf') (F.mapLoose m))
        ((Extension.ofConjointLeft Cf' (F.mapLoose m)).desc
          (F.mapCell (Extension.ofConjointLeft Cf m).cell)
          (Category.comp_id (F.map f)) (by simp)) =
      vcomp (hcomp (F.mapCell Cf.counit) (F.mapCell (Extension.ofConjointLeft Cf m).cell))
        (Globular.comp (Globular.whiskerRight (F.mapUnit c)
            (F.mapLoose (Extension.ofConjointLeft Cf m).loose))
          (leftUnitor (F.mapLoose (Extension.ofConjointLeft Cf m).loose)))
        (by simp) (by simp) := by
  refine (congrArg (Globular.comp (Globular.whiskerRight (conjointMap F Cf Cf') (F.mapLoose m)) ·)
    (Extension.ofConjointLeft_desc Cf' (F.mapLoose m)
      (F.mapCell (Extension.ofConjointLeft Cf m).cell)
      (Category.comp_id (F.map f)) (by simp))).trans ?_
  rw [Globular.comp_def, Globular.whiskerRight_def,
    ← PseudoDoubleCategory.vcomp_assoc
      (hcomp (conjointMap F Cf Cf') (cellId (F.mapLoose m))) _
      (leftUnitor (F.mapLoose (Extension.ofConjointLeft Cf m).loose))
      (f₁₂ := 𝟙 (F.obj c)) (g₁₂ := F.map (𝟙 b)) (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := 𝟙 (F.obj b)),
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp (F.map f))
      (hh := Category.id_comp (F.map (𝟙 b))),
    PseudoDoubleCategory.id_vcomp, conjointMap_vcomp_counit]
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id (F.mapCell (Extension.ofConjointLeft Cf m).cell)]
  rw [PseudoDoubleCategory.interchange (hf := by rw [F.map_id, Category.comp_id])
      (hg := Category.comp_id _) (hh := by rw [F.map_id, Category.comp_id]),
    ← Globular.whiskerRight_def,
    PseudoDoubleCategory.vcomp_assoc_right_globular_middle, ← Globular.comp_def]

private theorem ofConjointLeft_comparison_vcomp_desc (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ c} (Cf : Conjoint f) (Cf' : Conjoint (F.map f)) (m : Loose a b) :
    Globular.comp
        (Globular.comp (F.mapComp Cf.loose m)
          (Globular.whiskerRight (conjointMap F Cf Cf') (F.mapLoose m)))
        ((Extension.ofConjointLeft Cf' (F.mapLoose m)).desc
          (F.mapCell (Extension.ofConjointLeft Cf m).cell)
          (Category.comp_id (F.map f)) (by simp)) =
      cellId (F.mapLoose (Extension.ofConjointLeft Cf m).loose) := by
  refine (Globular.comp_assoc _ _ _).trans
    ((congrArg (Globular.comp (F.mapComp Cf.loose m) ·)
      (ofConjointLeft_comparison_vcomp_desc_aux F Cf Cf' m)).trans ?_)
  let E_D := Extension.ofConjointLeft Cf m
  have h1 : vcomp (F.mapComp Cf.loose m)
      (vcomp (hcomp (F.mapCell Cf.counit) (F.mapCell E_D.cell))
        (Globular.comp (Globular.whiskerRight (F.mapUnit c) (F.mapLoose E_D.loose))
          (leftUnitor (F.mapLoose E_D.loose)))
        (by simp : F.map (𝟙 c) ≫ 𝟙 (F.obj c) = 𝟙 (F.obj c))
        (by simp : F.map (𝟙 b) ≫ 𝟙 (F.obj b) = 𝟙 (F.obj b)))
      (Category.id_comp (𝟙 (F.obj c))) (Category.id_comp (𝟙 (F.obj b))) =
      vcomp (F.mapCell (hcomp Cf.counit E_D.cell)) (F.mapGlobular (leftUnitor E_D.loose))
        (by simp : F.map (𝟙 c) ≫ 𝟙 (F.obj c) = 𝟙 (F.obj c))
        (by simp : F.map (𝟙 b) ≫ 𝟙 (F.obj b) = 𝟙 (F.obj b)) := by
    rw [← PseudoDoubleCategory.vcomp_assoc (F.mapComp Cf.loose m)
        (hcomp (F.mapCell Cf.counit) (F.mapCell E_D.cell)) _
        (f₁₂ := F.map (𝟙 c)) (g₁₂ := F.map (𝟙 b))
        (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := 𝟙 (F.obj b)),
      ← F.mapComp_naturality Cf.counit E_D.cell,
      PseudoDoubleCategory.vcomp_assoc (F.mapCell (hcomp Cf.counit E_D.cell))
        (F.mapComp (looseId c) E_D.loose) _
        (f₁₂ := F.map (𝟙 c)) (g₁₂ := F.map (𝟙 b))
        (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := 𝟙 (F.obj b)),
      ← Globular.comp_def, F.mapUnit_left E_D.loose]
  have h2 : vcomp (F.mapCell (hcomp Cf.counit E_D.cell)) (F.mapGlobular (leftUnitor E_D.loose))
      (by simp : F.map (𝟙 c) ≫ 𝟙 (F.obj c) = 𝟙 (F.obj c))
      (by simp : F.map (𝟙 b) ≫ 𝟙 (F.obj b) = 𝟙 (F.obj b)) =
      cellId (F.mapLoose E_D.loose) := by
    have hself : vcomp (hcomp Cf.counit E_D.cell) (leftUnitor E_D.loose)
        (Category.comp_id (𝟙 c)) (Category.comp_id (𝟙 b)) = cellId E_D.loose := by
      have hd : E_D.desc E_D.cell (Category.comp_id f) (Category.id_comp (𝟙 b)) =
          vcomp (hcomp Cf.counit E_D.cell) (leftUnitor E_D.loose)
            (Category.comp_id (𝟙 c)) (Category.comp_id (𝟙 b)) := by
        rw [Extension.ofConjointLeft_desc, PseudoDoubleCategory.unitCell_id,
          PseudoDoubleCategory.vcomp_id]
      exact hd.symm.trans (Extension.desc_self E_D)
    have hfc : vcomp (F.mapCell (hcomp Cf.counit E_D.cell)) (F.mapCell (leftUnitor E_D.loose))
        (by rw [← F.map_comp, Category.comp_id]) (by rw [← F.map_comp, Category.comp_id]) =
        F.mapCell (cellId E_D.loose) :=
      (F.mapCell_vcomp _ _ _ _).symm.trans (congrArg F.mapCell hself)
    have hfc' := congrArg (Cell.cast · (F.map_id c) (F.map_id b)) hfc
    rw [PseudoDoubleCategory.cast_vcomp] at hfc'
    rw [PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right]
    exact hfc'.trans ((PrelaxDoubleFunctor.mapGlobular_def F.toPrelaxDoubleFunctor
      (cellId E_D.loose)).symm.trans (F.mapGlobular_cellId E_D.loose))
  refine (Globular.comp_def _ _).trans ?_
  exact h1.trans h2

private theorem isOpcartesianCell_mapCell_ofConjointLeft (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ c} (Cf : Conjoint f) (Cf' : Conjoint (F.map f)) (m : Loose a b) :
    IsOpcartesianCell (F.mapCell (Extension.ofConjointLeft Cf m).cell) := by
  let E_D := Extension.ofConjointLeft Cf m
  let E_E := Extension.ofConjointLeft Cf' (F.mapLoose m)
  let φ : Globular (F.mapLoose E_D.loose) E_E.loose :=
    Globular.comp (F.mapComp Cf.loose m)
      (Globular.whiskerRight (conjointMap F Cf Cf') (F.mapLoose m))
  let ψ : Globular E_E.loose (F.mapLoose E_D.loose) :=
    E_E.desc (F.mapCell E_D.cell) (Category.comp_id (F.map f)) (by simp)
  have hψ : vcomp E_E.cell ψ (Category.comp_id (F.map f)) (by simp) = F.mapCell E_D.cell :=
    E_E.vcomp_desc (F.mapCell E_D.cell) (Category.comp_id (F.map f)) (by simp)
  have hψφ : Globular.comp ψ φ = cellId E_E.loose := by
    refine IsOpcartesianCell.vcomp_ext E_E.cell (Category.comp_id (F.map f))
      (Category.comp_id (𝟙 (F.obj b))) ?_
    have hc : vcomp (F.mapCell E_D.cell) φ (Category.comp_id (F.map f)) (by simp) =
        E_E.cell := ofConjointLeft_comparison_vcomp F Cf Cf' m
    rw [Globular.comp_def,
      ← PseudoDoubleCategory.vcomp_assoc E_E.cell ψ φ
        (f₁₂ := F.map f) (g₁₂ := F.map (𝟙 b))
        (hf₁₂ := Category.comp_id (F.map f)) (hg₁₂ := by simp)
        (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := 𝟙 (F.obj b)),
      hψ,
      hc, PseudoDoubleCategory.vcomp_id]
  let e : GlobularIso (F.mapLoose E_D.loose) E_E.loose :=
    { hom := φ
      inv := ψ
      hom_inv_id := (Globular.comp_def φ ψ).symm.trans
        (ofConjointLeft_comparison_vcomp_desc F Cf Cf' m)
      inv_hom_id := (Globular.comp_def ψ φ).symm.trans hψφ }
  have hcell : F.mapCell E_D.cell =
      vcomp E_E.cell e.inv (by simp) (by simp) :=
    hψ.symm
  rw [hcell]
  have : IsIsoCell e.inv := by
    rw [← CellIso.symm_hom]
    exact e.symm.isIsoCell
  exact (IsOpcartesianCell.vcomp_iso_iff E_E.cell e.inv (by simp) (by simp)).mpr
    E_E.isOpcartesianCell

private theorem unit_vcomp_companionMap_whiskerLeft (F : OplaxDoubleFunctor D E) {a b d : D}
    {g : b ⟶ d} (m : Loose a b) (Cg : Companion g) (Cg' : Companion (F.map g)) :
    vcomp (hcomp (F.mapCell (cellId m)) (F.mapCell Cg.unit))
        (Globular.whiskerLeft (F.mapLoose m) (companionMap F Cg Cg'))
        (Category.comp_id (F.map (𝟙 a))) (Category.comp_id (F.map g)) =
      vcomp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
        (hcomp (cellId (F.mapLoose m)) Cg'.unit)
        (by simp : 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) = F.map (𝟙 a)) (Category.id_comp (F.map g)) := by
  rw [Globular.whiskerLeft_def,
    ← PseudoDoubleCategory.interchange (hf := by simp)
      (hg := by rw [F.map_id, Category.comp_id]) (hh := Category.comp_id _),
    unit_vcomp_companionMap, F.mapCell_id, PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.interchange (hf := by simp)
      (hg := Category.comp_id _) (hh := Category.id_comp _),
    ← Globular.whiskerLeft_def]

private theorem ofCompanionRight_comparison_vcomp (F : OplaxDoubleFunctor D E) {a b d : D}
    {g : b ⟶ d} (m : Loose a b) (Cg : Companion g) (Cg' : Companion (F.map g)) :
    vcomp (F.mapCell (Extension.ofCompanionRight m Cg).cell)
        (Globular.comp (F.mapComp m Cg.loose)
          (Globular.whiskerLeft (F.mapLoose m) (companionMap F Cg Cg')))
        (by rw [F.map_id, Category.comp_id]) (Category.comp_id (F.map g)) =
      (Extension.ofCompanionRight (F.mapLoose m) Cg').cell := by
  have hcell : F.mapCell (Extension.ofCompanionRight m Cg).cell =
      vcomp (F.mapCell (rightUnitorInv m)) (F.mapCell (hcomp (cellId m) Cg.unit))
        (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.id_comp]) :=
    F.mapCell_vcomp (rightUnitorInv m) (hcomp (cellId m) Cg.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp g)
  have h0 : vcomp (F.mapCell (Extension.ofCompanionRight m Cg).cell)
      (Globular.comp (F.mapComp m Cg.loose)
        (Globular.whiskerLeft (F.mapLoose m) (companionMap F Cg Cg')))
      (by rw [F.map_id, Category.comp_id]) (Category.comp_id (F.map g)) =
      vcomp (vcomp (F.mapCell (rightUnitorInv m)) (F.mapCell (hcomp (cellId m) Cg.unit))
          (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.id_comp]))
        (Globular.comp (F.mapComp m Cg.loose)
          (Globular.whiskerLeft (F.mapLoose m) (companionMap F Cg Cg')))
        (by rw [F.map_id, Category.comp_id]) (Category.comp_id (F.map g)) := by
    rw [hcell]
    rfl
  refine h0.trans ?_
  rw [Extension.ofCompanionRight_cell, Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell (rightUnitorInv m))
      (F.mapCell (hcomp (cellId m) Cg.unit)) _
      (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (hcomp (cellId m) Cg.unit))
      (F.mapComp m Cg.loose) _
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map g),
    F.mapComp_naturality (cellId m) Cg.unit,
    PseudoDoubleCategory.vcomp_assoc (F.mapComp m (looseId b))
      (hcomp (F.mapCell (cellId m)) (F.mapCell Cg.unit)) _
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map g) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g),
    unit_vcomp_companionMap_whiskerLeft,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp m (looseId b))
      (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b)) _
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b)),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (rightUnitorInv m))
      (vcomp (F.mapComp m (looseId b))
        (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b)) _ _)
      (hcomp (cellId (F.mapLoose m)) Cg'.unit)
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b)),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (rightUnitorInv m))
      (F.mapComp m (looseId b)) (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b))
      (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map (𝟙 b)),
    mapCell_rightUnitorInv_vcomp_mapUnit, PseudoDoubleCategory.vcomp_cast_left]

private theorem ofCompanionRight_comparison_vcomp_desc_aux (F : OplaxDoubleFunctor D E)
    {a b d : D} {g : b ⟶ d} (m : Loose a b) (Cg : Companion g) (Cg' : Companion (F.map g)) :
    Globular.comp (Globular.whiskerLeft (F.mapLoose m) (companionMap F Cg Cg'))
        ((Extension.ofCompanionRight (F.mapLoose m) Cg').desc
          (F.mapCell (Extension.ofCompanionRight m Cg).cell)
          (by simp) (Category.comp_id (F.map g))) =
      vcomp (hcomp (F.mapCell (Extension.ofCompanionRight m Cg).cell) (F.mapCell Cg.counit))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose (Extension.ofCompanionRight m Cg).loose)
            (F.mapUnit d))
          (rightUnitor (F.mapLoose (Extension.ofCompanionRight m Cg).loose)))
        (by simp) (by simp) := by
  refine (congrArg (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (companionMap F Cg Cg')) ·)
    (Extension.ofCompanionRight_desc (F.mapLoose m) Cg'
      (F.mapCell (Extension.ofCompanionRight m Cg).cell)
      (by simp) (Category.comp_id (F.map g)))).trans ?_
  rw [Globular.comp_def, Globular.whiskerLeft_def,
    ← PseudoDoubleCategory.vcomp_assoc
      (hcomp (cellId (F.mapLoose m)) (companionMap F Cg Cg')) _
      (rightUnitor (F.mapLoose (Extension.ofCompanionRight m Cg).loose))
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := 𝟙 (F.obj d)) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj d)),
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (F.map (𝟙 a)))
      (hg := Category.id_comp (F.map g)) (hh := Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, companionMap_vcomp_counit]
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id (F.mapCell (Extension.ofCompanionRight m Cg).cell)]
  rw [PseudoDoubleCategory.interchange (hf := by rw [F.map_id, Category.comp_id])
      (hg := Category.comp_id _) (hh := by rw [F.map_id, Category.comp_id]),
    ← Globular.whiskerLeft_def,
    PseudoDoubleCategory.vcomp_assoc_right_globular_middle, ← Globular.comp_def]

private theorem ofCompanionRight_comparison_vcomp_desc (F : OplaxDoubleFunctor D E) {a b d : D}
    {g : b ⟶ d} (m : Loose a b) (Cg : Companion g) (Cg' : Companion (F.map g)) :
    Globular.comp
        (Globular.comp (F.mapComp m Cg.loose)
          (Globular.whiskerLeft (F.mapLoose m) (companionMap F Cg Cg')))
        ((Extension.ofCompanionRight (F.mapLoose m) Cg').desc
          (F.mapCell (Extension.ofCompanionRight m Cg).cell)
          (by simp) (Category.comp_id (F.map g))) =
      cellId (F.mapLoose (Extension.ofCompanionRight m Cg).loose) := by
  refine (Globular.comp_assoc _ _ _).trans
    ((congrArg (Globular.comp (F.mapComp m Cg.loose) ·)
      (ofCompanionRight_comparison_vcomp_desc_aux F m Cg Cg')).trans ?_)
  let E_D := Extension.ofCompanionRight m Cg
  have h1 : vcomp (F.mapComp m Cg.loose)
      (vcomp (hcomp (F.mapCell E_D.cell) (F.mapCell Cg.counit))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose E_D.loose) (F.mapUnit d))
          (rightUnitor (F.mapLoose E_D.loose)))
        (by simp : F.map (𝟙 a) ≫ 𝟙 (F.obj a) = 𝟙 (F.obj a))
        (by simp : F.map (𝟙 d) ≫ 𝟙 (F.obj d) = 𝟙 (F.obj d)))
      (Category.id_comp (𝟙 (F.obj a))) (Category.id_comp (𝟙 (F.obj d))) =
      vcomp (F.mapCell (hcomp E_D.cell Cg.counit)) (F.mapGlobular (rightUnitor E_D.loose))
        (by simp : F.map (𝟙 a) ≫ 𝟙 (F.obj a) = 𝟙 (F.obj a))
        (by simp : F.map (𝟙 d) ≫ 𝟙 (F.obj d) = 𝟙 (F.obj d)) := by
    rw [← PseudoDoubleCategory.vcomp_assoc (F.mapComp m Cg.loose)
        (hcomp (F.mapCell E_D.cell) (F.mapCell Cg.counit)) _
        (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 d))
        (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj d)),
      ← F.mapComp_naturality E_D.cell Cg.counit,
      PseudoDoubleCategory.vcomp_assoc (F.mapCell (hcomp E_D.cell Cg.counit))
        (F.mapComp E_D.loose (looseId d)) _
        (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 d))
        (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj d)),
      ← Globular.comp_def, F.mapUnit_right E_D.loose]
  have h2 : vcomp (F.mapCell (hcomp E_D.cell Cg.counit)) (F.mapGlobular (rightUnitor E_D.loose))
      (by simp : F.map (𝟙 a) ≫ 𝟙 (F.obj a) = 𝟙 (F.obj a))
      (by simp : F.map (𝟙 d) ≫ 𝟙 (F.obj d) = 𝟙 (F.obj d)) =
      cellId (F.mapLoose E_D.loose) := by
    have hself : vcomp (hcomp E_D.cell Cg.counit) (rightUnitor E_D.loose)
        (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 d)) = cellId E_D.loose := by
      have hd : E_D.desc E_D.cell (Category.id_comp (𝟙 a)) (Category.comp_id g) =
          vcomp (hcomp E_D.cell Cg.counit) (rightUnitor E_D.loose)
            (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 d)) := by
        rw [Extension.ofCompanionRight_desc, PseudoDoubleCategory.unitCell_id,
          PseudoDoubleCategory.vcomp_id]
      exact hd.symm.trans (Extension.desc_self E_D)
    have hfc : vcomp (F.mapCell (hcomp E_D.cell Cg.counit)) (F.mapCell (rightUnitor E_D.loose))
        (by rw [← F.map_comp, Category.comp_id]) (by rw [← F.map_comp, Category.comp_id]) =
        F.mapCell (cellId E_D.loose) :=
      (F.mapCell_vcomp _ _ _ _).symm.trans (congrArg F.mapCell hself)
    have hfc' := congrArg (Cell.cast · (F.map_id a) (F.map_id d)) hfc
    rw [PseudoDoubleCategory.cast_vcomp] at hfc'
    rw [PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right]
    exact hfc'.trans ((PrelaxDoubleFunctor.mapGlobular_def F.toPrelaxDoubleFunctor
      (cellId E_D.loose)).symm.trans (F.mapGlobular_cellId E_D.loose))
  refine (Globular.comp_def _ _).trans ?_
  exact h1.trans h2

private theorem isOpcartesianCell_mapCell_ofCompanionRight (F : OplaxDoubleFunctor D E)
    {a b d : D} {g : b ⟶ d} (m : Loose a b) (Cg : Companion g) (Cg' : Companion (F.map g)) :
    IsOpcartesianCell (F.mapCell (Extension.ofCompanionRight m Cg).cell) := by
  let E_D := Extension.ofCompanionRight m Cg
  let E_E := Extension.ofCompanionRight (F.mapLoose m) Cg'
  let φ : Globular (F.mapLoose E_D.loose) E_E.loose :=
    Globular.comp (F.mapComp m Cg.loose)
      (Globular.whiskerLeft (F.mapLoose m) (companionMap F Cg Cg'))
  let ψ : Globular E_E.loose (F.mapLoose E_D.loose) :=
    E_E.desc (F.mapCell E_D.cell) (by simp) (Category.comp_id (F.map g))
  have hψ : vcomp E_E.cell ψ (by simp) (Category.comp_id (F.map g)) = F.mapCell E_D.cell :=
    E_E.vcomp_desc (F.mapCell E_D.cell) (by simp) (Category.comp_id (F.map g))
  have hψφ : Globular.comp ψ φ = cellId E_E.loose := by
    refine IsOpcartesianCell.vcomp_ext E_E.cell (Category.comp_id (𝟙 (F.obj a)))
      (Category.comp_id (F.map g)) ?_
    have hc : vcomp (F.mapCell E_D.cell) φ (by simp) (Category.comp_id (F.map g)) =
        E_E.cell := ofCompanionRight_comparison_vcomp F m Cg Cg'
    rw [Globular.comp_def,
      ← PseudoDoubleCategory.vcomp_assoc E_E.cell ψ φ
        (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map g)
        (hf₁₂ := by simp) (hg₁₂ := Category.comp_id (F.map g))
        (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj d)),
      hψ,
      hc, PseudoDoubleCategory.vcomp_id]
  let e : GlobularIso (F.mapLoose E_D.loose) E_E.loose :=
    { hom := φ
      inv := ψ
      hom_inv_id := (Globular.comp_def φ ψ).symm.trans
        (ofCompanionRight_comparison_vcomp_desc F m Cg Cg')
      inv_hom_id := (Globular.comp_def ψ φ).symm.trans hψφ }
  have hcell : F.mapCell E_D.cell =
      vcomp E_E.cell e.inv (by simp) (by simp) :=
    hψ.symm
  rw [hcell]
  have : IsIsoCell e.inv := by
    rw [← CellIso.symm_hom]
    exact e.symm.isIsoCell
  exact (IsOpcartesianCell.vcomp_iso_iff E_E.cell e.inv (by simp) (by simp)).mpr
    E_E.isOpcartesianCell

end Helpers

section Preservation

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- An oplax double functor sends any opcartesian cell whose frames admit conjoints/companions in
both source and target to an opcartesian cell, without requiring normality. -/
theorem isOpcartesianCell_mapCell_of_conjoint_of_companion (F : OplaxDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (Cf : Conjoint f) (Cg : Companion g) (Cf' : Conjoint (F.map f)) (Cg' : Companion (F.map g))
    (α : Cell m n f g) [IsOpcartesianCell α] : IsOpcartesianCell (F.mapCell α) := by
  have hc1 : IsOpcartesianCell (F.mapCell (Extension.ofConjointLeft Cf m).cell) :=
    isOpcartesianCell_mapCell_ofConjointLeft F Cf Cf' m
  have hc2 : IsOpcartesianCell (F.mapCell (Extension.ofCompanionRight (Cf.loose ⊙ m) Cg).cell) :=
    isOpcartesianCell_mapCell_ofCompanionRight F (Cf.loose ⊙ m) Cg Cg'
  have hcc : F.mapCell (Extension.ofConjointCompanion Cf m Cg).cell =
      vcomp (F.mapCell (Extension.ofConjointLeft Cf m).cell)
        (F.mapCell (Extension.ofCompanionRight (Cf.loose ⊙ m) Cg).cell)
        (by rw [← F.map_comp, Category.comp_id]) (by rw [← F.map_comp, Category.id_comp]) :=
    (congrArg F.mapCell
        (Extension.ofConjointLeft_cell_vcomp_ofCompanionRight_cell Cf m Cg).symm).trans
      (F.mapCell_vcomp (Extension.ofConjointLeft Cf m).cell
        (Extension.ofCompanionRight (Cf.loose ⊙ m) Cg).cell
        (Category.comp_id f) (Category.id_comp g))
  have hc : IsOpcartesianCell (F.mapCell (Extension.ofConjointCompanion Cf m Cg).cell) := by
    rw [hcc]
    exact @isOpcartesianCell_vcomp_of_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc1 hc2 _ _
  let e := (Extension.ofConjointCompanion Cf m Cg).uniqueUpToIso (Extension.ofIsOpcartesianCell α)
  have hα : α = vcomp (Extension.ofConjointCompanion Cf m Cg).cell e.hom
      (Category.comp_id f) (Category.comp_id g) :=
    (Extension.cell_vcomp_uniqueUpToIso_hom (Extension.ofConjointCompanion Cf m Cg)
      (Extension.ofIsOpcartesianCell α)).symm
  have hα' : F.mapCell α = vcomp (F.mapCell (Extension.ofConjointCompanion Cf m Cg).cell)
      (F.mapCell e.hom) (by simp) (by simp) :=
    (congrArg F.mapCell hα).trans (F.mapCell_vcomp _ _ _ _)
  rw [hα']
  have : IsIsoCell (F.mapCell e.hom) := F.isIsoCell_mapCell e.hom
  exact (IsOpcartesianCell.vcomp_iso_iff
    (F.mapCell (Extension.ofConjointCompanion Cf m Cg).cell) (F.mapCell e.hom)
    (by simp) (by simp)).mpr hc

/-- An oplax double functor between equipments preserves opcartesian cells. -/
instance isOpcartesianCell_mapCell [IsEquipment D] [IsEquipment E] (F : OplaxDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsOpcartesianCell α] : IsOpcartesianCell (F.mapCell α) :=
  F.isOpcartesianCell_mapCell_of_conjoint_of_companion
    (Conjoint.choose f) (Companion.choose g)
    (Conjoint.choose (F.map f)) (Companion.choose (F.map g)) α

/-- Image of an extension under an oplax double functor between equipments. Exposed so `loose` and
`cell` retain their definitional types. -/
@[expose]
noncomputable def mapExtension [IsEquipment D] [IsEquipment E] (F : OplaxDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d} (Ext : Extension f m g) :
    Extension (F.map f) (F.mapLoose m) (F.map g) :=
  Extension.ofIsOpcartesianCell (F.mapCell Ext.cell)

@[simp]
theorem mapExtension_loose [IsEquipment D] [IsEquipment E] (F : OplaxDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d} (Ext : Extension f m g) :
    (F.mapExtension Ext).loose = F.mapLoose Ext.loose := (rfl)

@[simp]
theorem mapExtension_cell [IsEquipment D] [IsEquipment E] (F : OplaxDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d} (Ext : Extension f m g) :
    (F.mapExtension Ext).cell = F.mapCell Ext.cell := (rfl)

/-- An oplax double functor between equipments sends strongly cocartesian morphisms for `srcTgt D`
to strongly cocartesian morphisms for `srcTgt E`. -/
instance isStronglyCocartesian_mapLooseArrow_map [IsEquipment D] [IsEquipment E]
    (F : OplaxDoubleFunctor D E) {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D}
    (u : R ⟶ S) (φ : X ⟶ Y) [h : (PseudoDoubleCategory.srcTgt D).IsStronglyCocartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsStronglyCocartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
  subst_hom_lift (PseudoDoubleCategory.srcTgt D) u φ
  rcases X with ⟨a, b, m⟩
  rcases Y with ⟨c, d, n⟩
  rcases φ with ⟨f, g, α⟩
  have : IsOpcartesianCell α :=
    (isOpcartesianCell_iff_isStronglyCocartesian α).mpr h
  exact IsOpcartesianCell.isStronglyCocartesian (F.mapCell α)

/-- An oplax double functor between equipments sends strongly cartesian morphisms for
`(srcTgt D).op` to strongly cartesian morphisms for `(srcTgt E).op`. -/
instance isStronglyCartesian_mapLooseArrow_op_map [IsEquipment D] [IsEquipment E]
    (F : OplaxDoubleFunctor D E) {R S : (D × D)ᵒᵖ} {X Y : (LooseArrow.{u₁, v₁, w₁, x₁} D)ᵒᵖ}
    (u : R ⟶ S) (φ : X ⟶ Y) [h : (PseudoDoubleCategory.srcTgt D).op.IsStronglyCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).op.IsStronglyCartesian
      ((F.toFunctor.prod F.toFunctor).op.map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.op.map φ) := by
  have : (PseudoDoubleCategory.srcTgt D).IsStronglyCocartesian u.unop φ.unop :=
    Functor.IsStronglyCocartesian.unop_of_isStronglyCartesian u φ
  exact Functor.IsStronglyCartesian.op_of_isStronglyCocartesian
    ((F.toFunctor.prod F.toFunctor).map u.unop)
    (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ.unop)

end Preservation

section ExtendIso

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  [IsEquipment D] [IsEquipment E] [IsEquipment K]

/-- Canonical globular isomorphism comparing `F.mapLoose (IsEquipment.extend f m g)` with
`IsEquipment.extend (F.map f) (F.mapLoose m) (F.map g)`. -/
noncomputable def extendIso (F : OplaxDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    GlobularIso (F.mapLoose (IsEquipment.extend f m g))
      (IsEquipment.extend (F.map f) (F.mapLoose m) (F.map g)) :=
  (Extension.ofIsOpcartesianCell (F.mapCell (IsEquipment.extendCell f m g))).uniqueUpToIso
    (Extension.ofIsOpcartesianCell (IsEquipment.extendCell (F.map f) (F.mapLoose m) (F.map g)))

@[simp]
theorem mapCell_vcomp_extendIso_hom (F : OplaxDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    vcomp (F.mapCell (IsEquipment.extendCell f m g)) (F.extendIso f m g).hom
        (Category.comp_id (F.map f)) (Category.comp_id (F.map g)) =
      IsEquipment.extendCell (F.map f) (F.mapLoose m) (F.map g) :=
  Extension.cell_vcomp_uniqueUpToIso_hom
    (Extension.ofIsOpcartesianCell (F.mapCell (IsEquipment.extendCell f m g)))
    (Extension.ofIsOpcartesianCell (IsEquipment.extendCell (F.map f) (F.mapLoose m) (F.map g)))
    (Category.comp_id (F.map f)) (Category.comp_id (F.map g))

@[simp]
theorem extendCell_vcomp_extendIso_inv (F : OplaxDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    vcomp (IsEquipment.extendCell (F.map f) (F.mapLoose m) (F.map g)) (F.extendIso f m g).inv
        (Category.comp_id (F.map f)) (Category.comp_id (F.map g)) =
      F.mapCell (IsEquipment.extendCell f m g) :=
  Extension.cell_vcomp_uniqueUpToIso_inv
    (Extension.ofIsOpcartesianCell (F.mapCell (IsEquipment.extendCell f m g)))
    (Extension.ofIsOpcartesianCell (IsEquipment.extendCell (F.map f) (F.mapLoose m) (F.map g)))
    (Category.comp_id (F.map f)) (Category.comp_id (F.map g))

private theorem mapCell_extendCell_vcomp_extendIso_eqToIso_right (F : OplaxDoubleFunctor D E)
    {a c e : D} (f : a ⟶ c) (m : Loose a e) :
    vcomp (F.mapCell (IsEquipment.extendCell f m (𝟙 e)))
        (vcomp (F.extendIso f m (𝟙 e)).hom (GlobularIso.eqToIso (by rw [F.map_id])).hom
          (by simp : 𝟙 (F.obj c) ≫ (Iso.refl (F.obj c)).hom = 𝟙 (F.obj c))
          (by simp : 𝟙 (F.obj e) ≫ (Iso.refl (F.obj e)).hom = 𝟙 (F.obj e)))
        (Category.comp_id (F.map f)) (by rw [F.map_id, Category.comp_id]) =
      IsEquipment.extendCell (F.map f) (F.mapLoose m) (𝟙 (F.obj e)) := by
  have he : F.map (𝟙 e) = 𝟙 (F.obj e) := F.map_id e
  rw [← PseudoDoubleCategory.vcomp_assoc (F.mapCell (IsEquipment.extendCell f m (𝟙 e)))
      (F.extendIso f m (𝟙 e)).hom _ (f₁₂ := F.map f) (g₁₂ := F.map (𝟙 e)),
    mapCell_vcomp_extendIso_hom]
  exact IsEquipment.extendCell_vcomp_eqToIso_extend_hom rfl he (F.mapLoose m)

private theorem mapCell_extendCell_vcomp_extendIso_eqToIso_left (F : OplaxDoubleFunctor D E)
    {e b d : D} (n : Loose e b) (g : b ⟶ d) :
    vcomp (F.mapCell (IsEquipment.extendCell (𝟙 e) n g))
        (vcomp (F.extendIso (𝟙 e) n g).hom (GlobularIso.eqToIso (by rw [F.map_id])).hom
          (by simp : 𝟙 (F.obj e) ≫ (Iso.refl (F.obj e)).hom = 𝟙 (F.obj e))
          (by simp : 𝟙 (F.obj d) ≫ (Iso.refl (F.obj d)).hom = 𝟙 (F.obj d)))
        (by rw [F.map_id, Category.comp_id]) (Category.comp_id (F.map g)) =
      IsEquipment.extendCell (𝟙 (F.obj e)) (F.mapLoose n) (F.map g) := by
  have he : F.map (𝟙 e) = 𝟙 (F.obj e) := F.map_id e
  rw [← PseudoDoubleCategory.vcomp_assoc (F.mapCell (IsEquipment.extendCell (𝟙 e) n g))
      (F.extendIso (𝟙 e) n g).hom _ (f₁₂ := F.map (𝟙 e)) (g₁₂ := F.map g),
    mapCell_vcomp_extendIso_hom]
  exact IsEquipment.extendCell_vcomp_eqToIso_extend_hom he rfl (F.mapLoose n)

/-- Naturality of `extendIso` with respect to globular cells. -/
theorem extendIso_naturality (F : OplaxDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (g : b ⟶ d) {m m' : Loose a b} (α : Globular m m') :
    Globular.comp (F.mapGlobular (IsEquipment.extendMap f g α)) (F.extendIso f m' g).hom =
      Globular.comp (F.extendIso f m g).hom
        (IsEquipment.extendMap (F.map f) (F.map g) (F.mapGlobular α)) := by
  refine IsOpcartesianCell.vcomp_ext (F.mapCell (IsEquipment.extendCell f m g))
    (Category.comp_id (F.map f)) (Category.comp_id (F.map g)) ?_
  rw [Globular.comp_def, Globular.comp_def,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (IsEquipment.extendCell f m g)) _ _
      (f₁₂ := F.map f) (g₁₂ := F.map g),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (IsEquipment.extendCell f m g)) _ _
      (f₁₂ := F.map f) (g₁₂ := F.map g),
    mapCell_vcomp_extendIso_hom, IsEquipment.extendCell_vcomp_extendMap,
    PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
    ← F.mapCell_vcomp (hf := Category.comp_id f) (hg := Category.comp_id g),
    IsEquipment.extendCell_vcomp_extendMap, F.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell α)
      (F.mapCell (IsEquipment.extendCell f m' g)) (F.extendIso f m' g).hom
      (f₂₃ := F.map f) (g₂₃ := F.map g),
    mapCell_vcomp_extendIso_hom, F.mapCell_globular α,
    PseudoDoubleCategory.vcomp_cast_left]

/-- Compatibility of `extendIso` with `IsEquipment.extendCompIso` for composable frames. -/
theorem extendIso_comp (F : OplaxDoubleFunctor D E) {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (m : Loose a b) (g : b ⟶ d) (k : d ⟶ e') :
    Globular.comp (F.mapGlobular (IsEquipment.extendCompIso f h m g k).hom)
        (Globular.comp (F.extendIso h (IsEquipment.extend f m g) k).hom
          (IsEquipment.extendMap (F.map h) (F.map k) (F.extendIso f m g).hom)) =
      Globular.comp (F.extendIso (f ≫ h) m (g ≫ k)).hom
        (Globular.comp (GlobularIso.eqToIso (by rw [F.map_comp, F.map_comp])).hom
          (IsEquipment.extendCompIso (F.map f) (F.map h) (F.mapLoose m)
            (F.map g) (F.map k)).hom) := by
  refine IsOpcartesianCell.vcomp_ext (F.mapCell (IsEquipment.extendCell (f ≫ h) m (g ≫ k)))
    (Category.comp_id (F.map (f ≫ h))) (Category.comp_id (F.map (g ≫ k))) ?_
  have hr : vcomp (F.mapCell (IsEquipment.extendCell (f ≫ h) m (g ≫ k)))
      (Globular.comp (F.extendIso (f ≫ h) m (g ≫ k)).hom
        (Globular.comp (GlobularIso.eqToIso (by rw [F.map_comp, F.map_comp])).hom
          (IsEquipment.extendCompIso (F.map f) (F.map h) (F.mapLoose m)
            (F.map g) (F.map k)).hom))
      (Category.comp_id (F.map (f ≫ h))) (Category.comp_id (F.map (g ≫ k))) =
      vcomp (IsEquipment.extendCell (F.map f) (F.mapLoose m) (F.map g))
        (IsEquipment.extendCell (F.map h)
          (IsEquipment.extend (F.map f) (F.mapLoose m) (F.map g)) (F.map k))
        (F.map_comp f h).symm (F.map_comp g k).symm := by
    simp only [Globular.comp_def]
    rw [← PseudoDoubleCategory.vcomp_assoc _ (F.extendIso (f ≫ h) m (g ≫ k)).hom _
        (f₁₂ := F.map (f ≫ h)) (g₁₂ := F.map (g ≫ k)),
      mapCell_vcomp_extendIso_hom,
      ← PseudoDoubleCategory.vcomp_assoc _ (GlobularIso.eqToIso _).hom _
        (f₁₂ := F.map f ≫ F.map h) (g₁₂ := F.map g ≫ F.map k),
      IsEquipment.extendCell_vcomp_eqToIso_extend_hom (F.map_comp f h) (F.map_comp g k)]
    exact IsEquipment.extendCell_vcomp_extendCompIso_hom_cast (F.map f) (F.map h) (F.mapLoose m)
      (F.map g) (F.map k) _ _
  simp only [Globular.comp_def]
  rw [← PseudoDoubleCategory.vcomp_assoc (F.mapCell (IsEquipment.extendCell (f ≫ h) m (g ≫ k))) _ _
      (f₁₂ := F.map (f ≫ h)) (g₁₂ := F.map (g ≫ k)),
    PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
    ← F.mapCell_vcomp (hf := Category.comp_id (f ≫ h)) (hg := Category.comp_id (g ≫ k)),
    IsEquipment.extendCell_vcomp_extendCompIso_hom, F.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell (IsEquipment.extendCell f m g))
      (F.mapCell (IsEquipment.extendCell h (IsEquipment.extend f m g) k)) _
      (f₂₃ := F.map h) (g₂₃ := F.map k),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (IsEquipment.extendCell h _ k))
      (F.extendIso h _ k).hom _ (f₁₂ := F.map h) (g₁₂ := F.map k),
    mapCell_vcomp_extendIso_hom, IsEquipment.extendCell_vcomp_extendMap,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (IsEquipment.extendCell f m g))
      (F.extendIso f m g).hom _ (f₁₂ := F.map f) (g₁₂ := F.map g),
    mapCell_vcomp_extendIso_hom]
  simpa only [Globular.comp_def] using hr.symm

/-- Compatibility of `extendIso` with `IsEquipment.extendLooseCompIso` and `F.mapComp`. -/
theorem extendIso_looseComp (F : OplaxDoubleFunctor D E) {a b c d e : D}
    (f : a ⟶ c) (m : Loose a e) (n : Loose e b) (g : b ⟶ d) :
    Globular.comp (F.mapGlobular (IsEquipment.extendLooseCompIso f m n g).hom)
        (Globular.comp (F.mapComp (IsEquipment.extend f m (𝟙 e)) (IsEquipment.extend (𝟙 e) n g))
          (hcomp
            (Globular.comp (F.extendIso f m (𝟙 e)).hom
              (GlobularIso.eqToIso (by rw [F.map_id])).hom)
            (Globular.comp (F.extendIso (𝟙 e) n g).hom
              (GlobularIso.eqToIso (by rw [F.map_id])).hom))) =
      Globular.comp (F.extendIso f (m ⊙ n) g).hom
        (Globular.comp
          (IsEquipment.extendMap (F.map f) (F.map g) (F.mapComp m n))
          (IsEquipment.extendLooseCompIso (F.map f) (F.mapLoose m) (F.mapLoose n)
            (F.map g)).hom) := by
  refine IsOpcartesianCell.vcomp_ext (F.mapCell (IsEquipment.extendCell f (m ⊙ n) g))
    (Category.comp_id (F.map f)) (Category.comp_id (F.map g)) ?_
  simp only [Globular.comp_def]
  trans vcomp (F.mapComp m n)
    (hcomp (IsEquipment.extendCell (F.map f) (F.mapLoose m) (𝟙 (F.obj e)))
      (IsEquipment.extendCell (𝟙 (F.obj e)) (F.mapLoose n) (F.map g)))
    (Category.id_comp (F.map f)) (Category.id_comp (F.map g))
  · -- The left composite reduces by naturality and the two one-sided comparisons.
    rw [← PseudoDoubleCategory.vcomp_assoc (F.mapCell (IsEquipment.extendCell f (m ⊙ n) g)) _ _
        (f₁₂ := F.map f) (g₁₂ := F.map g),
      PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
      ← F.mapCell_vcomp (hf := Category.comp_id f) (hg := Category.comp_id g),
      IsEquipment.extendCell_vcomp_extendLooseCompIso_hom,
      ← PseudoDoubleCategory.vcomp_assoc
        (F.mapCell (hcomp (IsEquipment.extendCell f m (𝟙 e)) (IsEquipment.extendCell (𝟙 e) n g)))
        (F.mapComp (IsEquipment.extend f m (𝟙 e)) (IsEquipment.extend (𝟙 e) n g)) _
        (f₁₂ := F.map f) (g₁₂ := F.map g),
      F.mapComp_naturality,
      PseudoDoubleCategory.vcomp_assoc (F.mapComp m n) (hcomp _ _) (hcomp _ _)
        (f₂₃ := F.map f) (g₂₃ := F.map g),
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id (F.map f))
        (hg := by rw [F.map_id, Category.comp_id]) (hh := Category.comp_id (F.map g)),
      mapCell_extendCell_vcomp_extendIso_eqToIso_right,
      mapCell_extendCell_vcomp_extendIso_eqToIso_left]
  · -- The right composite reduces by the extension universal cell equations.
    symm
    rw [← PseudoDoubleCategory.vcomp_assoc (F.mapCell (IsEquipment.extendCell f (m ⊙ n) g)) _ _
        (f₁₂ := F.map f) (g₁₂ := F.map g),
      mapCell_vcomp_extendIso_hom,
      ← PseudoDoubleCategory.vcomp_assoc (IsEquipment.extendCell _ _ _)
        (IsEquipment.extendMap _ _ _) _ (f₁₂ := F.map f) (g₁₂ := F.map g),
      IsEquipment.extendCell_vcomp_extendMap,
      PseudoDoubleCategory.vcomp_assoc (F.mapComp m n)
        (IsEquipment.extendCell (F.map f) (F.mapLoose m ⊙ F.mapLoose n) (F.map g)) _
        (f₂₃ := F.map f) (g₂₃ := F.map g),
      IsEquipment.extendCell_vcomp_extendLooseCompIso_hom]

@[simp]
theorem id_extendIso (D : Type u₁) [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] [IsEquipment D] {a b c d : D}
    (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    (OplaxDoubleFunctor.id D).extendIso f m g = CellIso.refl (IsEquipment.extend f m g) := by
  refine CellIso.ext_hom (IsOpcartesianCell.vcomp_ext (IsEquipment.extendCell f m g)
    (Category.comp_id f) (Category.comp_id g) ?_)
  have h := mapCell_vcomp_extendIso_hom (OplaxDoubleFunctor.id D) f m g
  dsimp only [OplaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id] at h ⊢
  rw [h, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id]

theorem comp_extendIso_hom (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    ((F.comp G).extendIso f m g).hom =
      Globular.comp (G.mapGlobular (F.extendIso f m g).hom)
        (G.extendIso (F.map f) (F.mapLoose m) (F.map g)).hom := by
  refine IsOpcartesianCell.vcomp_ext
    (G.mapCell (F.mapCell (IsEquipment.extendCell f m g)))
    (Category.comp_id (G.map (F.map f))) (Category.comp_id (G.map (F.map g))) ?_
  have hl : vcomp ((F.comp G).mapCell (IsEquipment.extendCell f m g))
      ((F.comp G).extendIso f m g).hom
      (Category.comp_id _) (Category.comp_id _) =
      IsEquipment.extendCell ((F.comp G).map f) ((F.comp G).mapLoose m) ((F.comp G).map g) :=
    mapCell_vcomp_extendIso_hom (F.comp G) f m g
  have hr : vcomp (G.mapCell (F.mapCell (IsEquipment.extendCell f m g)))
      (Globular.comp (G.mapGlobular (F.extendIso f m g).hom)
        (G.extendIso (F.map f) (F.mapLoose m) (F.map g)).hom)
      (Category.comp_id (G.map (F.map f))) (Category.comp_id (G.map (F.map g))) =
      IsEquipment.extendCell (G.map (F.map f)) (G.mapLoose (F.mapLoose m)) (G.map (F.map g)) := by
    rw [Globular.comp_def,
      ← PseudoDoubleCategory.vcomp_assoc (G.mapCell (F.mapCell (IsEquipment.extendCell f m g)))
        (G.mapGlobular (F.extendIso f m g).hom)
        (G.extendIso (F.map f) (F.mapLoose m) (F.map g)).hom
        (f₁₂ := G.map (F.map f)) (g₁₂ := G.map (F.map g)),
      PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
      ← G.mapCell_vcomp (hf := Category.comp_id (F.map f)) (hg := Category.comp_id (F.map g)),
      mapCell_vcomp_extendIso_hom, mapCell_vcomp_extendIso_hom]
  exact hl.trans hr.symm

end ExtendIso

end TauCeti.OplaxDoubleFunctor
