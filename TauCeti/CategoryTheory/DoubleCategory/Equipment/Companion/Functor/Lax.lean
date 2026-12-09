/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Terminal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Preservation of companions and conjoints by lax double functors

A lax double functor `F : LaxDoubleFunctor D E` whose codomain unit comparison `F.mapUnit b` is
invertible sends any companion `C : Companion f` of `f : a ⟶ b` to a companion
`F.mapCompanion C : Companion (F.map f)` on `F.mapLoose C.loose`, and any conjoint
`G : Conjoint f` to a conjoint `F.mapConjoint G : Conjoint (F.map f)`.

Normality is genuinely required: the non-normal lax double functor `LaxDoubleFunctor.boolMonoid`
from the terminal pseudo double category to `MonoidalDouble (Type 0)` picking the boolean AND
monoid fails to preserve the identity companion.

## Main declarations

* `TauCeti.LaxDoubleFunctor.mapCompanion` and `TauCeti.LaxDoubleFunctor.mapConjoint`:
  preservation of companions and conjoints with `id`, `comp`, and `mapComp` laws.
* `TauCeti.LaxDoubleFunctor.boolMonoid`, `TauCeti.LaxDoubleFunctor.not_isNormal_boolMonoid`, and
  `TauCeti.LaxDoubleFunctor.not_exists_companion_boolMonoid`: non-normal counterexample.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6, the paragraph after Example 6.4.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace LaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapCompanion_unit_vcomp_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    vcomp (vcomp (F.mapUnit a) (F.mapCell C.unit)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (Category.comp_id _) (by rw [F.map_id, Iso.refl_inv, Category.comp_id]))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  have hinv : vcomp (F.mapUnit b) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
      (Category.id_comp _) (by rw [Category.id_comp, Iso.refl_inv]) =
      cellId (looseId (F.obj b)) := by
    have h := (IsIsoCell.toGlobularIso (F.mapUnit b)).hom_inv_id
    rwa [IsIsoCell.toGlobularIso_hom] at h
  rw [vcomp_assoc_right_globular_left,
    ← vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit)
      (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
      (f₁₂ := F.map f) (g₁₂ := F.map f) (f₂₃ := F.map f) (g₂₃ := 𝟙 (F.obj b))
      (f₁₂₃ := F.map f) (g₁₂₃ := F.map f)
      (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.comp_id])
      (Category.comp_id _) (by rw [F.map_id, Iso.refl_inv, Category.comp_id]),
    ← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f),
    C.unit_vcomp_counit, vcomp_assoc_globular_left, ← F.mapUnit_naturality f,
    vcomp_assoc_right_globular_right, hinv, vcomp_id]

private theorem mapCompanion_hcomp_aux (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    hcomp (vcomp (F.mapUnit a) (F.mapCell C.unit)
        (f'' := 𝟙 (F.obj a)) (g'' := F.map f)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (f'' := F.map f) (g'' := 𝟙 (F.obj b))
        (Category.comp_id _) (by rw [F.map_id, Iso.refl_inv, Category.comp_id])) =
      vcomp (vcomp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
          (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
          (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
        (Globular.whiskerLeft (F.mapLoose C.loose) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv)
        (Category.comp_id _) (by rw [F.map_id, Category.comp_id]) := by
  have h1 : vcomp (F.mapUnit a) (F.mapCell C.unit) (f'' := 𝟙 (F.obj a)) (g'' := F.map f)
      (by rw [Category.id_comp, F.map_id]) (Category.id_comp _) =
      vcomp (vcomp (F.mapUnit a) (F.mapCell C.unit) _ _) (cellId (F.mapLoose C.loose))
        (Category.comp_id _) (Category.comp_id _) := (vcomp_id _).symm
  have h2 : vcomp (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
      (f'' := F.map f) (g'' := 𝟙 (F.obj b)) (Category.comp_id _)
      (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) =
      vcomp (vcomp (cellId (F.mapLoose C.loose)) (F.mapCell C.counit)
          (Category.id_comp _) (Category.id_comp _))
        (IsIsoCell.toGlobularIso (F.mapUnit b)).inv (f'' := F.map f) (g'' := 𝟙 (F.obj b))
        (Category.comp_id _) (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) := by
    rw [id_vcomp]
  have hmid : hcomp (vcomp (F.mapUnit a) (F.mapCell C.unit) (f'' := 𝟙 (F.obj a)) (g'' := F.map f)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
      (vcomp (cellId (F.mapLoose C.loose)) (F.mapCell C.counit)
        (Category.id_comp _) (Category.id_comp _)) =
      vcomp (hcomp (F.mapUnit a) (cellId (F.mapLoose C.loose)))
        (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _) :=
    interchange _ _ _ _ _ _ _
  rw [h1, h2, interchange (f'' := 𝟙 (F.obj a)) (g'' := F.map f) (h'' := 𝟙 (F.obj b))
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := by rw [F.map_id, Iso.refl_inv, Category.comp_id]),
    hmid, ← Globular.whiskerRight_def, ← Globular.whiskerLeft_def]

private theorem mapCompanion_unit_hcomp_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp (vcomp (F.mapUnit a) (F.mapCell C.unit) (f'' := 𝟙 (F.obj a)) (g'' := F.map f)
            (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
            (f'' := F.map f) (g'' := 𝟙 (F.obj b)) (Category.comp_id _)
            (by rw [F.map_id, Iso.refl_inv, Category.comp_id])))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _)
      (Category.comp_id _) = cellId (F.mapLoose C.loose) := by
  have hfg : vcomp (F.mapCell (hcomp C.unit C.counit)) (F.mapGlobular (rightUnitor C.loose))
        (by rw [F.map_id, Category.comp_id]) (by rw [F.map_id, Category.comp_id]) =
      F.mapGlobular (vcomp (hcomp C.unit C.counit) (rightUnitor C.loose)
        (Category.comp_id _) (Category.comp_id _)) := by
    have hcomp := (F.mapGlobular_comp (hcomp C.unit C.counit) (rightUnitor C.loose)).symm
    simp [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def] at hcomp ⊢
  rw [mapCompanion_hcomp_aux F C, vcomp_assoc_right_globular_left, vcomp_assoc_right_globular_right,
    ← Globular.comp_def _ (rightUnitor (F.mapLoose C.loose)),
    ← F.mapComp_vcomp_mapGlobular_rightUnitor C.loose, Globular.comp_def,
    vcomp_assoc (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
      (hcomp (F.mapCell C.unit) (F.mapCell C.counit)) _
      (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := F.map (𝟙 b)) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map (𝟙 b))
      (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    ← vcomp_assoc (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
      (F.mapComp C.loose (looseId b)) (F.mapGlobular (rightUnitor C.loose))
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b)) (f₁₂₃ := F.map (𝟙 a)) (g₁₂₃ := F.map (𝟙 b))
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
    F.mapComp_naturality C.unit C.counit,
    vcomp_assoc (F.mapComp (looseId a) C.loose) (F.mapCell (hcomp C.unit C.counit))
      (F.mapGlobular (rightUnitor C.loose)) (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b))
      (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj b))
      (Category.id_comp _) (Category.id_comp _)
      (by rw [F.map_id, Category.comp_id]) (by rw [F.map_id, Category.comp_id]),
    hfg,
    ← vcomp_assoc ((F.mapUnit a).whiskerRight (F.mapLoose C.loose))
      (F.mapComp (looseId a) C.loose)
      (F.mapGlobular (vcomp (hcomp C.unit C.counit) (rightUnitor C.loose)
        (Category.comp_id _) (Category.comp_id _)))
      (by simp) (by simp) (by simp) (by simp)
      (Category.id_comp _) (Category.id_comp _) (by simp) (by simp)]
  simp only [← Globular.comp_def, ← Globular.comp_assoc, ← F.mapGlobular_leftUnitorInv C.loose,
    ← F.mapGlobular_comp]
  simp only [Globular.comp_def]
  exact (congrArg F.mapGlobular C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor).trans
    (F.mapGlobular_cellId C.loose)

/-- A lax double functor whose unit comparison at `b` is invertible sends any companion of
`f : a ⟶ b` to a companion of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapCompanion (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
    (Category.comp_id _) (by rw [F.map_id, Iso.refl_inv, Category.comp_id])
  unit := vcomp (F.mapUnit a) (F.mapCell C.unit)
    (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)
  unit_vcomp_counit := by exact mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact mapCompanion_unit_hcomp_counit F C

@[simp]
theorem mapCompanion_loose (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := (rfl)

@[simp]
theorem mapCompanion_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (Category.comp_id _) (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) := (rfl)

@[simp]
theorem mapCompanion_unit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (F.mapUnit a) (F.mapCell C.unit)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _) := (rfl)

/-- `F.mapGlobular` carries canonical comparisons between companions to canonical comparisons. -/
theorem mapGlobular_uniqueUpToIso_companion (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map f),
    F.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
    ← F.mapCell_vcomp C₁.unit (C₁.uniqueUpToIso C₂).hom (Category.comp_id _) (Category.comp_id _),
    Companion.unit_vcomp_uniqueUpToIso_hom]

@[simp]
theorem mapCompanion_cast (F : LaxDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h; simp

@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (id D).mapCompanion C = C :=
  Companion.ext_of_unit rfl (heq_of_eq (id_vcomp _))

@[simp]
theorem comp_mapCompanion (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit b)] [IsIsoCell (G.mapUnit (F.obj b))]
    (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion, comp, PrelaxDoubleFunctor.comp]
  rw [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, vcomp_cast_right,
    vcomp_assoc (G.mapUnit (F.obj a)) (G.mapCell (F.mapUnit a)) (G.mapCell (F.mapCell C.unit))
      (f₁₂ := 𝟙 (G.obj (F.obj a))) (g₁₂ := 𝟙 (G.obj (F.obj a)))
      (f₂₃ := G.map (𝟙 (F.obj a))) (g₂₃ := G.map (F.map f))
      (by simp) (by simp) (by simp) (by simp),
    ← G.mapCell_vcomp]

private theorem mapComp_companion_aux (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g) :
    vcomp (rightUnitorInv (F.mapLoose C₁.loose))
        (vcomp (vcomp (hcomp (cellId (F.mapLoose C₁.loose)) (F.mapUnit b))
            (hcomp (F.mapCell (cellId C₁.loose)) (F.mapCell C₂.unit))
            (f'' := 𝟙 (F.obj a)) (g'' := F.map g)
            (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
          (F.mapComp C₁.loose C₂.loose)
          (f'' := 𝟙 (F.obj a)) (g'' := F.map g) (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (F.mapGlobular (rightUnitorInv C₁.loose))
        (F.mapCell (hcomp (cellId C₁.loose) C₂.unit))
        (f'' := 𝟙 (F.obj a)) (g'' := F.map g)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _) := by
  have hmid :
      vcomp (vcomp (hcomp (cellId (F.mapLoose C₁.loose)) (F.mapUnit b))
          (hcomp (F.mapCell (cellId C₁.loose)) (F.mapCell C₂.unit))
          (f'' := 𝟙 (F.obj a)) (g'' := F.map g)
          (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
        (F.mapComp C₁.loose C₂.loose)
        (f'' := 𝟙 (F.obj a)) (g'' := F.map g) (Category.comp_id _) (Category.comp_id _) =
      vcomp (Globular.whiskerLeft (F.mapLoose C₁.loose) (F.mapUnit b))
        (vcomp (F.mapComp C₁.loose (looseId b)) (F.mapCell (hcomp (cellId C₁.loose) C₂.unit))
          (Category.id_comp _) (Category.id_comp _))
        (f'' := 𝟙 (F.obj a)) (g'' := F.map g)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _) :=
    (vcomp_assoc (hcomp (cellId (F.mapLoose C₁.loose)) (F.mapUnit b))
        (hcomp (F.mapCell (cellId C₁.loose)) (F.mapCell C₂.unit)) (F.mapComp C₁.loose C₂.loose)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)).trans
      (by rw [F.mapComp_naturality (cellId C₁.loose) C₂.unit, Globular.whiskerLeft_def])
  rw [hmid, F.mapGlobular_rightUnitorInv C₁.loose, Globular.comp_def, Globular.comp_def]
  exact ((vcomp_assoc (rightUnitorInv (F.mapLoose C₁.loose))
        (vcomp (Globular.whiskerLeft (F.mapLoose C₁.loose) (F.mapUnit b))
          (F.mapComp C₁.loose (looseId b)) (Category.id_comp _) (Category.id_comp _))
        (F.mapCell (hcomp (cellId C₁.loose) C₂.unit))
        (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj b))
        (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := F.map g)
        (f₁₂₃ := 𝟙 (F.obj a)) (g₁₂₃ := F.map g)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      (congrArg (fun x => vcomp (rightUnitorInv (F.mapLoose C₁.loose)) x
          (Category.id_comp _) (Category.id_comp _))
        (vcomp_assoc (Globular.whiskerLeft (F.mapLoose C₁.loose) (F.mapUnit b))
          (F.mapComp C₁.loose (looseId b)) (F.mapCell (hcomp (cellId C₁.loose) C₂.unit))
          (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj b))
          (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g)
          (f₁₂₃ := 𝟙 (F.obj a)) (g₁₂₃ := F.map g)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)))).symm

/-- On companions `C₁` and `C₂`, `F.mapComp` agrees with the canonical comparison between
`(F.mapCompanion C₁).comp (F.mapCompanion C₂)` and `F.mapCompanion (C₁.comp C₂)`. -/
theorem mapComp_companion_eq_uniqueUpToIso (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (C₁ : Companion f) (C₂ : Companion g) :
    F.mapComp C₁.loose C₂.loose =
      (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).uniqueUpToIso
        ((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g))).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit ((F.mapCompanion C₁).comp (F.mapCompanion C₂))
    ((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g)) (F.mapComp C₁.loose C₂.loose) ?_
  dsimp only [Companion.comp, mapCompanion, Companion.cast]
  have hcid : cellId (F.mapLoose C₁.loose) =
      vcomp (cellId (F.mapLoose C₁.loose)) (F.mapCell (cellId C₁.loose))
        (by rw [Category.id_comp, F.map_id]) (by rw [Category.id_comp, F.map_id]) := by
    rw [F.mapCell_id, vcomp_cast_right, id_vcomp]
  rw [vcomp_assoc (vcomp (F.mapUnit a) (F.mapCell C₁.unit) _ _)
      (rightUnitorInv (F.mapLoose C₁.loose)) _ (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := F.map g)
      (f₁₂₃ := 𝟙 (F.obj a)) (g₁₂₃ := F.map f ≫ F.map g),
    vcomp_assoc _ _ (F.mapComp C₁.loose C₂.loose) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := F.map g)
      (f₁₂₃ := 𝟙 (F.obj a)) (g₁₂₃ := F.map f ≫ F.map g),
    hcid, interchange (hf := by rw [Category.id_comp, F.map_id])
      (hg := by rw [Category.id_comp, F.map_id]) (hh := Category.id_comp _),
    vcomp_assoc (rightUnitorInv (F.mapLoose C₁.loose)) _ (F.mapComp C₁.loose C₂.loose)
      (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := F.map g) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := F.map g),
    mapComp_companion_aux F C₁ C₂,
    vcomp_assoc (F.mapUnit a) (F.mapCell C₁.unit) _
      (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := F.map f) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map f ≫ F.map g)
      (f₁₂₃ := 𝟙 (F.obj a)) (g₁₂₃ := F.map f ≫ F.map g)
      (by rw [Category.id_comp, F.map_id]) (Category.id_comp _) (Category.comp_id _) rfl
      (Category.id_comp _) rfl (by rw [Category.id_comp, F.map_id]) (Category.id_comp _),
    ← vcomp_assoc (F.mapCell C₁.unit) (F.mapGlobular (rightUnitorInv C₁.loose)) _
      (Category.comp_id _) (Category.comp_id _) (by rw [Category.id_comp, F.map_id])
      (Category.id_comp _) (by rw [F.map_id, Category.id_comp]) rfl (Category.comp_id _) rfl,
    F.mapGlobular_def, vcomp_cast_right,
    ← F.mapCell_vcomp C₁.unit (rightUnitorInv C₁.loose) (Category.comp_id _) (Category.comp_id _),
    cast_vcomp, ← vcomp_cast_right (F.mapUnit a) _ rfl (F.map_comp f g)
      (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)]
  exact congrArg (fun x => vcomp (F.mapUnit a) x
      (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
    (F.cast_mapCell_vcomp
      (vcomp C₁.unit (rightUnitorInv C₁.loose) (Category.comp_id _) (Category.comp_id _))
      (hcomp (cellId C₁.loose) C₂.unit) (Category.id_comp _) rfl rfl (F.map_comp f g)).symm

instance isIsoCell_mapComp_companion (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (C₁ : Companion f) (C₂ : Companion g) :
    IsIsoCell (F.mapComp C₁.loose C₂.loose) := by
  rw [F.mapComp_companion_eq_uniqueUpToIso C₁ C₂]
  exact (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).uniqueUpToIso _).isIsoCell

private theorem mapConjoint_unit_vcomp_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    vcomp (vcomp (F.mapUnit a) (F.mapCell G.unit)
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id]))
      (vcomp (F.mapCell G.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  have hinv : vcomp (F.mapUnit b) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
      (Category.id_comp _) (by rw [Category.id_comp, Iso.refl_inv]) =
      cellId (looseId (F.obj b)) := by
    have h := (IsIsoCell.toGlobularIso (F.mapUnit b)).hom_inv_id
    rwa [IsIsoCell.toGlobularIso_hom] at h
  rw [vcomp_assoc_right_globular_left,
    ← vcomp_assoc (F.mapCell G.unit) (F.mapCell G.counit)
      (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
      (f₁₂ := F.map f) (g₁₂ := F.map f) (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := F.map f)
      (f₁₂₃ := F.map f) (g₁₂₃ := F.map f)
      (by rw [← F.map_comp, Category.comp_id]) (by rw [← F.map_comp, Category.id_comp])
      (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _),
    ← F.mapCell_vcomp G.unit G.counit (Category.comp_id f) (Category.id_comp f),
    G.unit_vcomp_counit, vcomp_assoc_globular_left, ← F.mapUnit_naturality f,
    vcomp_assoc_right_globular_right, hinv, vcomp_id]

private theorem mapConjoint_hcomp_aux (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    hcomp (vcomp (F.mapCell G.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (f'' := 𝟙 (F.obj b)) (g'' := F.map f)
        (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _))
      (vcomp (F.mapUnit a) (F.mapCell G.unit)
        (f'' := F.map f) (g'' := 𝟙 (F.obj a))
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id])) =
      vcomp (vcomp (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a))
          (hcomp (F.mapCell G.counit) (F.mapCell G.unit))
          (Category.id_comp _) (by rw [Category.id_comp, F.map_id]))
        (Globular.whiskerRight (IsIsoCell.toGlobularIso (F.mapUnit b)).inv (F.mapLoose G.loose))
        (by rw [F.map_id, Category.comp_id]) (Category.comp_id _) := by
  have h1 : vcomp (F.mapCell G.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
      (f'' := 𝟙 (F.obj b)) (g'' := F.map f)
      (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _) =
      vcomp (vcomp (cellId (F.mapLoose G.loose)) (F.mapCell G.counit)
          (Category.id_comp _) (Category.id_comp _))
        (IsIsoCell.toGlobularIso (F.mapUnit b)).inv (f'' := 𝟙 (F.obj b)) (g'' := F.map f)
        (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _) := by
    rw [id_vcomp]
  have h2 : vcomp (F.mapUnit a) (F.mapCell G.unit) (f'' := F.map f) (g'' := 𝟙 (F.obj a))
      (Category.id_comp _) (by rw [Category.id_comp, F.map_id]) =
      vcomp (vcomp (F.mapUnit a) (F.mapCell G.unit) _ _) (cellId (F.mapLoose G.loose))
        (Category.comp_id _) (Category.comp_id _) := (vcomp_id _).symm
  have hmid : hcomp (vcomp (cellId (F.mapLoose G.loose)) (F.mapCell G.counit)
        (Category.id_comp _) (Category.id_comp _))
      (vcomp (F.mapUnit a) (F.mapCell G.unit) (f'' := F.map f) (g'' := 𝟙 (F.obj a))
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id])) =
      vcomp (hcomp (cellId (F.mapLoose G.loose)) (F.mapUnit a))
        (hcomp (F.mapCell G.counit) (F.mapCell G.unit))
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id]) :=
    interchange _ _ _ _ _ _ _
  rw [h1, h2, interchange (f'' := 𝟙 (F.obj b)) (g'' := F.map f) (h'' := 𝟙 (F.obj a))
      (hf := by rw [F.map_id, Iso.refl_inv, Category.comp_id])
      (hg := Category.comp_id _) (hh := Category.comp_id _),
    hmid, ← Globular.whiskerRight_def, ← Globular.whiskerLeft_def]

private theorem mapConjoint_counit_hcomp_unit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    vcomp (vcomp (rightUnitorInv (F.mapLoose G.loose))
        (hcomp (vcomp (F.mapCell G.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
            (f'' := 𝟙 (F.obj b)) (g'' := F.map f)
            (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _))
          (vcomp (F.mapUnit a) (F.mapCell G.unit) (f'' := F.map f) (g'' := 𝟙 (F.obj a))
            (Category.id_comp _) (by rw [Category.id_comp, F.map_id])))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose G.loose)) (Category.comp_id _)
      (Category.comp_id _) = cellId (F.mapLoose G.loose) := by
  have hfg : vcomp (F.mapCell (hcomp G.counit G.unit)) (F.mapGlobular (leftUnitor G.loose))
        (by rw [F.map_id, Category.comp_id]) (by rw [F.map_id, Category.comp_id]) =
      F.mapGlobular (vcomp (hcomp G.counit G.unit) (leftUnitor G.loose)
        (Category.comp_id _) (Category.comp_id _)) := by
    have hcomp := (F.mapGlobular_comp (hcomp G.counit G.unit) (leftUnitor G.loose)).symm
    simp [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def] at hcomp ⊢
  rw [mapConjoint_hcomp_aux F G, vcomp_assoc_right_globular_left, vcomp_assoc_right_globular_right,
    ← Globular.comp_def _ (leftUnitor (F.mapLoose G.loose)),
    ← F.mapComp_vcomp_mapGlobular_leftUnitor G.loose, Globular.comp_def,
    vcomp_assoc (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a))
      (hcomp (F.mapCell G.counit) (F.mapCell G.unit)) _
      (f₁₂ := F.map (𝟙 b)) (g₁₂ := 𝟙 (F.obj a)) (f₂₃ := F.map (𝟙 b)) (g₂₃ := F.map (𝟙 a))
      (Category.id_comp _) (by rw [Category.id_comp, F.map_id])
      (Category.comp_id _) (Category.comp_id _),
    ← vcomp_assoc (hcomp (F.mapCell G.counit) (F.mapCell G.unit))
      (F.mapComp (looseId b) G.loose) (F.mapGlobular (leftUnitor G.loose))
      (f₁₂ := F.map (𝟙 b)) (g₁₂ := F.map (𝟙 a)) (f₁₂₃ := F.map (𝟙 b)) (g₁₂₃ := F.map (𝟙 a))
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
    F.mapComp_naturality G.counit G.unit,
    vcomp_assoc (F.mapComp G.loose (looseId a)) (F.mapCell (hcomp G.counit G.unit))
      (F.mapGlobular (leftUnitor G.loose)) (f₁₂ := F.map (𝟙 b)) (g₁₂ := F.map (𝟙 a))
      (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := 𝟙 (F.obj a))
      (Category.id_comp _) (Category.id_comp _)
      (by rw [F.map_id, Category.comp_id]) (by rw [F.map_id, Category.comp_id]),
    hfg,
    ← vcomp_assoc (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a))
      (F.mapComp G.loose (looseId a))
      (F.mapGlobular (vcomp (hcomp G.counit G.unit) (leftUnitor G.loose)
        (Category.comp_id _) (Category.comp_id _)))
      (by simp) (by simp) (by simp) (by simp)
      (Category.id_comp _) (Category.id_comp _) (by simp) (by simp)]
  simp only [← Globular.comp_def, ← Globular.comp_assoc, ← F.mapGlobular_rightUnitorInv G.loose,
    ← F.mapGlobular_comp]
  simp only [Globular.comp_def]
  exact (congrArg F.mapGlobular G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor).trans
    (F.mapGlobular_cellId G.loose)

/-- A lax double functor whose unit comparison at `b` is invertible sends any conjoint of
`f : a ⟶ b` to a conjoint of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapConjoint (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose G.loose
  counit := vcomp (F.mapCell G.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
    (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _)
  unit := vcomp (F.mapUnit a) (F.mapCell G.unit)
    (Category.id_comp _) (by rw [Category.id_comp, F.map_id])
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F G
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_counit_hcomp_unit F G

@[simp]
theorem mapConjoint_loose (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := (rfl)

@[simp]
theorem mapConjoint_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    (F.mapConjoint G).counit =
      vcomp (F.mapCell G.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _) := (rfl)

@[simp]
theorem mapConjoint_unit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    (F.mapConjoint G).unit =
      vcomp (F.mapUnit a) (F.mapCell G.unit)
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id]) := (rfl)

/-- `F.mapGlobular` carries canonical comparisons between conjoints to canonical comparisons. -/
theorem mapGlobular_uniqueUpToIso_conjoint (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ ?_
  dsimp only [mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell G₁.unit)
      (F.mapGlobular (G₁.uniqueUpToIso G₂).hom) (f₂₃ := F.map f) (g₂₃ := F.map (𝟙 a)),
    F.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
    ← F.mapCell_vcomp G₁.unit (G₁.uniqueUpToIso G₂).hom (Category.comp_id _) (Category.comp_id _),
    Conjoint.unit_vcomp_uniqueUpToIso_hom]

@[simp]
theorem mapConjoint_cast (F : LaxDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by
  subst h; simp

@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (id D).mapConjoint G = G :=
  Conjoint.ext_of_unit rfl (heq_of_eq (id_vcomp _))

@[simp]
theorem comp_mapConjoint (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit b)] [IsIsoCell (G.mapUnit (F.obj b))]
    (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint, comp, PrelaxDoubleFunctor.comp]
  rw [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, vcomp_cast_right,
    vcomp_assoc (G.mapUnit (F.obj a)) (G.mapCell (F.mapUnit a)) (G.mapCell (F.mapCell C.unit))
      (f₁₂ := 𝟙 (G.obj (F.obj a))) (g₁₂ := 𝟙 (G.obj (F.obj a)))
      (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (𝟙 (F.obj a)))
      (by simp) (by simp) (by simp) (by simp),
    ← G.mapCell_vcomp]

private theorem mapComp_conjoint_aux (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} (G₁ : Conjoint f) (G₂ : Conjoint g) :
    vcomp (leftUnitorInv (F.mapLoose G₁.loose))
        (vcomp (vcomp (hcomp (F.mapUnit b) (cellId (F.mapLoose G₁.loose)))
            (hcomp (F.mapCell G₂.unit) (F.mapCell (cellId G₁.loose)))
            (f'' := F.map g) (g'' := 𝟙 (F.obj a))
            (Category.id_comp _) (by rw [Category.id_comp, F.map_id]))
          (F.mapComp G₂.loose G₁.loose)
          (f'' := F.map g) (g'' := 𝟙 (F.obj a)) (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (F.mapGlobular (leftUnitorInv G₁.loose))
        (F.mapCell (hcomp G₂.unit (cellId G₁.loose)))
        (f'' := F.map g) (g'' := 𝟙 (F.obj a))
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id]) := by
  have hmid :
      vcomp (vcomp (hcomp (F.mapUnit b) (cellId (F.mapLoose G₁.loose)))
          (hcomp (F.mapCell G₂.unit) (F.mapCell (cellId G₁.loose)))
          (f'' := F.map g) (g'' := 𝟙 (F.obj a))
          (Category.id_comp _) (by rw [Category.id_comp, F.map_id]))
        (F.mapComp G₂.loose G₁.loose)
        (f'' := F.map g) (g'' := 𝟙 (F.obj a)) (Category.comp_id _) (Category.comp_id _) =
      vcomp (Globular.whiskerRight (F.mapUnit b) (F.mapLoose G₁.loose))
        (vcomp (F.mapComp (looseId b) G₁.loose) (F.mapCell (hcomp G₂.unit (cellId G₁.loose)))
          (Category.id_comp _) (Category.id_comp _))
        (f'' := F.map g) (g'' := 𝟙 (F.obj a))
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id]) :=
    (vcomp_assoc (hcomp (F.mapUnit b) (cellId (F.mapLoose G₁.loose)))
        (hcomp (F.mapCell G₂.unit) (F.mapCell (cellId G₁.loose))) (F.mapComp G₂.loose G₁.loose)
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id])
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id])).trans
      (by rw [F.mapComp_naturality G₂.unit (cellId G₁.loose), Globular.whiskerRight_def])
  rw [hmid, F.mapGlobular_leftUnitorInv G₁.loose, Globular.comp_def, Globular.comp_def]
  exact ((vcomp_assoc (leftUnitorInv (F.mapLoose G₁.loose))
        (vcomp (Globular.whiskerRight (F.mapUnit b) (F.mapLoose G₁.loose))
          (F.mapComp (looseId b) G₁.loose) (Category.id_comp _) (Category.id_comp _))
        (F.mapCell (hcomp G₂.unit (cellId G₁.loose)))
        (f₁₂ := 𝟙 (F.obj b)) (g₁₂ := 𝟙 (F.obj a))
        (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj a))
        (f₁₂₃ := F.map g) (g₁₂₃ := 𝟙 (F.obj a))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      (congrArg (fun x => vcomp (leftUnitorInv (F.mapLoose G₁.loose)) x
          (Category.id_comp _) (Category.id_comp _))
        (vcomp_assoc (Globular.whiskerRight (F.mapUnit b) (F.mapLoose G₁.loose))
          (F.mapComp (looseId b) G₁.loose) (F.mapCell (hcomp G₂.unit (cellId G₁.loose)))
          (f₁₂ := 𝟙 (F.obj b)) (g₁₂ := 𝟙 (F.obj a))
          (f₂₃ := F.map g) (g₂₃ := F.map (𝟙 a))
          (f₁₂₃ := F.map g) (g₁₂₃ := 𝟙 (F.obj a))
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)))).symm

/-- On conjoints `G₁` and `G₂`, `F.mapComp` (in contravariant order) agrees with the canonical
comparison between `(F.mapConjoint G₁).comp (F.mapConjoint G₂)` and
`F.mapConjoint (G₁.comp G₂)`. -/
theorem mapComp_conjoint_eq_uniqueUpToIso (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    F.mapComp G₂.loose G₁.loose =
      (((F.mapConjoint G₁).comp (F.mapConjoint G₂)).uniqueUpToIso
        ((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g))).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit ((F.mapConjoint G₁).comp (F.mapConjoint G₂))
    ((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g)) (F.mapComp G₂.loose G₁.loose) ?_
  dsimp only [Conjoint.comp, mapConjoint, Conjoint.cast]
  have hcid : cellId (F.mapLoose G₁.loose) =
      vcomp (cellId (F.mapLoose G₁.loose)) (F.mapCell (cellId G₁.loose))
        (by rw [Category.id_comp, F.map_id]) (by rw [Category.id_comp, F.map_id]) := by
    rw [F.mapCell_id, vcomp_cast_right, id_vcomp]
  rw [vcomp_assoc (vcomp (F.mapUnit a) (F.mapCell G₁.unit) _ _)
      (leftUnitorInv (F.mapLoose G₁.loose)) _ (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj a))
      (f₁₂₃ := F.map f ≫ F.map g) (g₁₂₃ := 𝟙 (F.obj a)),
    vcomp_assoc _ _ (F.mapComp G₂.loose G₁.loose) (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj a))
      (f₁₂₃ := F.map f ≫ F.map g) (g₁₂₃ := 𝟙 (F.obj a)),
    hcid, interchange (hf := Category.id_comp _) (hg := by rw [Category.id_comp, F.map_id])
      (hh := by rw [Category.id_comp, F.map_id]),
    vcomp_assoc (leftUnitorInv (F.mapLoose G₁.loose)) _ (F.mapComp G₂.loose G₁.loose)
      (f₁₂ := F.map g) (g₁₂ := 𝟙 (F.obj a)) (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj a)),
    mapComp_conjoint_aux F G₁ G₂,
    vcomp_assoc (F.mapUnit a) (F.mapCell G₁.unit) _
      (f₁₂ := F.map f) (g₁₂ := 𝟙 (F.obj a)) (f₂₃ := F.map f ≫ F.map g) (g₂₃ := F.map (𝟙 a))
      (f₁₂₃ := F.map f ≫ F.map g) (g₁₂₃ := 𝟙 (F.obj a))
      (Category.id_comp _) (by rw [Category.id_comp, F.map_id]) rfl (Category.comp_id _)
      rfl (Category.id_comp _) (Category.id_comp _) (by rw [Category.id_comp, F.map_id]),
    ← vcomp_assoc (F.mapCell G₁.unit) (F.mapGlobular (leftUnitorInv G₁.loose)) _
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _)
      (by rw [Category.id_comp, F.map_id]) rfl (by rw [F.map_id, Category.id_comp])
      rfl (Category.comp_id _),
    F.mapGlobular_def, vcomp_cast_right,
    ← F.mapCell_vcomp G₁.unit (leftUnitorInv G₁.loose) (Category.comp_id _) (Category.comp_id _),
    cast_vcomp, ← vcomp_cast_right (F.mapUnit a) _ (F.map_comp f g) rfl
      (Category.id_comp _) (by rw [Category.id_comp, F.map_id])]
  exact congrArg (fun x => vcomp (F.mapUnit a) x
      (Category.id_comp _) (by rw [Category.id_comp, F.map_id]))
    (F.cast_mapCell_vcomp
      (vcomp G₁.unit (leftUnitorInv G₁.loose) (Category.comp_id _) (Category.comp_id _))
      (hcomp G₂.unit (cellId G₁.loose)) rfl (Category.id_comp _) (F.map_comp f g) rfl).symm

instance isIsoCell_mapComp_conjoint (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    IsIsoCell (F.mapComp G₂.loose G₁.loose) := by
  rw [F.mapComp_conjoint_eq_uniqueUpToIso G₁ G₂]
  exact (((F.mapConjoint G₁).comp (F.mapConjoint G₂)).uniqueUpToIso _).isIsoCell

end LaxDoubleFunctor

namespace LaxDoubleFunctor

/-- The non-normal lax double functor from the terminal pseudo double category to
`MonoidalDouble (Type 0)` picking the boolean AND monoid `(Bool, true, (&&))`. -/
@[expose] def boolMonoid :
    LaxDoubleFunctor.{0, 0, 0, 0, 0, 0, 1, 0}
      (Discrete PUnit.{1}) (MonoidalDouble.{0} (Type 0)) where
  obj _ := MonoidalDouble.star (Type 0)
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  mapLoose _ := Bool
  mapCell _ := 𝟙 (Bool : Type 0)
  mapCell_id _ := by simp [MonoidalDouble.cellId_def, Cell.cast_rfl]
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := TypeCat.ofHom fun (_ : PUnit) => true
  mapComp _ _ := TypeCat.ofHom fun p : Bool × Bool => p.1 && p.2
  mapUnit_naturality _ := rfl
  mapComp_naturality _ _ := by
    rw [MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def, MonoidalCategory.id_tensorHom_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  mapComp_assoc _ _ _ := by
    simp only [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl, Globular.comp_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def, MonoidalDouble.vcomp_def,
      MonoidalDouble.hcomp_def, MonoidalDouble.cellId_def, MonoidalDouble.associator_def]
    apply ConcreteCategory.ext_apply
    rintro ⟨⟨a, b⟩, c⟩
    change ((a && b) && c) = (a && (b && c))
    exact Bool.and_assoc a b c
  mapUnit_left _ := by
    simp only [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl, Globular.comp_def,
      Globular.whiskerRight_def, MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def,
      MonoidalDouble.cellId_def, MonoidalDouble.leftUnitor_def]
    apply ConcreteCategory.ext_apply
    rintro ⟨p, b⟩
    change (true && b) = b
    simp
  mapUnit_right _ := by
    simp only [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl, Globular.comp_def,
      Globular.whiskerLeft_def, MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def,
      MonoidalDouble.cellId_def, MonoidalDouble.rightUnitor_def]
    apply ConcreteCategory.ext_apply
    rintro ⟨b, p⟩
    change (b && true) = b
    simp

@[simp]
theorem boolMonoid_mapLoose {a b : Discrete PUnit.{1}} (m : Loose a b) :
    boolMonoid.mapLoose m = Bool := (rfl)

@[simp]
theorem boolMonoid_mapUnit (a : Discrete PUnit.{1}) :
    boolMonoid.mapUnit a = TypeCat.ofHom fun (_ : PUnit) => true := (rfl)

@[simp]
theorem boolMonoid_mapComp {a b c : Discrete PUnit.{1}} (m : Loose a b) (n : Loose b c) :
    boolMonoid.mapComp m n = TypeCat.ofHom fun p : Bool × Bool => p.1 && p.2 := (rfl)

/-- `LaxDoubleFunctor.boolMonoid` is not normal, since `fun _ : PUnit => true` is not a
bijection. -/
theorem not_isNormal_boolMonoid : ¬ boolMonoid.IsNormal := by
  intro h
  have : IsIsoCell (boolMonoid.mapUnit (Discrete.mk PUnit.unit)) :=
    IsNormal.isIsoCell_mapUnit (F := boolMonoid) (Discrete.mk PUnit.unit)
  have hinv := (IsIsoCell.toGlobularIso (boolMonoid.mapUnit (Discrete.mk PUnit.unit))).inv_hom_id
  rw [IsIsoCell.toGlobularIso_hom, MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def] at hinv
  have heq := ConcreteCategory.congr_hom (C := Type 0) hinv
    (show boolMonoid.mapLoose (looseId (Discrete.mk PUnit.unit)) from false)
  change true = false at heq
  exact Bool.false_ne_true heq.symm

/-- `LaxDoubleFunctor.boolMonoid` does not preserve the companion `Companion.id` of the identity
arrow: `Bool` cannot carry a companion of `𝟙 (MonoidalDouble.star (Type 0))`. -/
theorem not_exists_companion_boolMonoid :
    ¬ ∃ C : Companion (boolMonoid.map (𝟙 (Discrete.mk PUnit.unit))),
      C.loose = boolMonoid.mapLoose (Companion.id (Discrete.mk PUnit.unit)).loose := by
  rintro ⟨C, hC⟩
  have hC' : C.loose = Bool := hC
  let e := C.uniqueUpToIso (Companion.id (MonoidalDouble.star (Type 0)))
  have hinv := e.hom_inv_id
  rw [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def] at hinv
  have h1 : ∀ x : C.loose, ConcreteCategory.hom (e.hom ≫ e.inv) x = x :=
    fun x => ConcreteCategory.congr_hom (C := Type 0) hinv x
  have : Subsingleton C.loose := ⟨fun x y => by
    have hxy : ConcreteCategory.hom e.hom x = ConcreteCategory.hom e.hom y := by
      have : Subsingleton (Companion.id (MonoidalDouble.star (Type 0))).loose := by
        rw [Companion.id_loose, MonoidalDouble.looseId_def]
        exact inferInstanceAs (Subsingleton PUnit)
      exact Subsingleton.elim _ _
    have hx := h1 x
    have hy := h1 y
    simp only [ConcreteCategory.comp_apply] at hx hy
    rw [← hx, ← hy]
    exact congrArg (ConcreteCategory.hom e.inv) hxy⟩
  have hsub : Subsingleton Bool := hC' ▸ inferInstance
  exact Bool.false_ne_true (Subsingleton.elim false true)

end LaxDoubleFunctor

end TauCeti
