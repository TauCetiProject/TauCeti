/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax

/-!
# Preservation of companions and conjoints by oplax double functors

An oplax double functor `F : OplaxDoubleFunctor D E` whose domain unit comparison `F.mapUnit a` is
invertible sends any companion `C : Companion f` of `f : a ⟶ b` to a companion
`F.mapCompanion C : Companion (F.map f)` on `F.mapLoose C.loose`, and any conjoint
`G : Conjoint f` to a conjoint `F.mapConjoint G : Conjoint (F.map f)`.

## Main declarations

* `TauCeti.OplaxDoubleFunctor.mapCompanion` and `TauCeti.OplaxDoubleFunctor.mapConjoint`:
  preservation of companions and conjoints with `id`, `comp`, and `mapComp` laws.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §6.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace OplaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapCompanion_unit_vcomp_counit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) :
    vcomp
      (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit)
        (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (F.mapUnit b) (Category.comp_id _)
        (by rw [F.map_id, Category.comp_id]))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  have hinv : vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapUnit a)
      (by simp) (Category.id_comp _) = cellId (looseId (F.obj a)) := by
    have h := (IsIsoCell.toGlobularIso (F.mapUnit a)).inv_hom_id
    rw [IsIsoCell.toGlobularIso_hom] at h
    exact h
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnit b)
      (f₁₂ := F.map f) (g₁₂ := F.map f)
      (f₂₃ := F.map f) (g₂₃ := 𝟙 (F.obj b))
      (f₁₂₃ := F.map f) (g₁₂₃ := F.map f)
      (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.comp_id])
      (Category.comp_id _) (by rw [F.map_id, Category.comp_id]),
    ← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f),
    C.unit_vcomp_counit,
    F.mapUnit_naturality f,
    PseudoDoubleCategory.vcomp_assoc_globular_left,
    hinv, PseudoDoubleCategory.id_vcomp]

private theorem mapCompanion_hcomp_aux (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) :
    hcomp (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit)
        (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (F.mapUnit b) (Category.comp_id _)
        (by rw [F.map_id, Category.comp_id])) =
      vcomp (vcomp (Globular.whiskerRight (IsIsoCell.toGlobularIso (F.mapUnit a)).inv
            (F.mapLoose C.loose))
          (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
          (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
        (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))
        (Category.comp_id _) (by rw [F.map_id, Category.comp_id]) := by
  have h1 : vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit)
      (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _) =
      vcomp (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit) _ _)
        (cellId (F.mapLoose C.loose)) (Category.comp_id _) (Category.comp_id _) :=
    (vcomp_id _).symm
  have h2 : vcomp (F.mapCell C.counit) (F.mapUnit b) (Category.comp_id _)
      (by rw [F.map_id, Category.comp_id]) =
      vcomp (vcomp (cellId (F.mapLoose C.loose)) (F.mapCell C.counit)
          (Category.id_comp _) (Category.id_comp _))
        (F.mapUnit b) (Category.comp_id _) (by rw [F.map_id, Category.comp_id]) := by
    rw [id_vcomp]
  have hmid : hcomp (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit)
        (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _))
      (vcomp (cellId (F.mapLoose C.loose)) (F.mapCell C.counit)
        (Category.id_comp _) (Category.id_comp _)) =
      vcomp (hcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (cellId (F.mapLoose C.loose)))
        (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
        (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _) :=
    interchange _ _ _ _ _ _ _
  rw [h1, h2, interchange (f'' := 𝟙 (F.obj a)) (g'' := F.map f) (h'' := 𝟙 (F.obj b))
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := by rw [F.map_id, Category.comp_id]),
    hmid, ← Globular.whiskerRight_def, ← Globular.whiskerLeft_def]

private theorem mapCompanion_unit_hcomp_counit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) :
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit)
            (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (F.mapUnit b) (Category.comp_id _)
            (by rw [F.map_id, Category.comp_id])))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.comp_id _)
      (Category.comp_id _) = cellId (F.mapLoose C.loose) := by
  rw [mapCompanion_hcomp_aux,
    vcomp_assoc_globular_left (leftUnitorInv (F.mapLoose C.loose))
      (vcomp
        (Globular.whiskerRight (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapLoose C.loose))
        (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)) _,
    vcomp_assoc_globular_left (leftUnitorInv (F.mapLoose C.loose))
      (Globular.whiskerRight (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapLoose C.loose)) _,
    ← Globular.comp_def (leftUnitorInv (F.mapLoose C.loose)) _,
    F.leftUnitorInv_vcomp_whiskerRight_inv C.loose, Globular.comp_def,
    vcomp_assoc (F.mapGlobular (leftUnitorInv C.loose))
      (F.mapComp (looseId a) C.loose) (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
      (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map (𝟙 b)),
    ← F.mapComp_naturality C.unit C.counit,
    vcomp_assoc_globular_left _ (F.mapCell (hcomp C.unit C.counit)) _, F.mapGlobular_vcomp,
    F.mapCell_globular, vcomp_cast_left,
    vcomp_assoc (F.mapGlobular (vcomp (leftUnitorInv C.loose) (hcomp C.unit C.counit)
        (Category.id_comp _) (Category.id_comp _)))
      (F.mapComp C.loose (looseId b))
      (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))
      (by simp) (by simp) (Category.id_comp _) (Category.id_comp _)
      (by simp) (by simp) (Category.id_comp _) (Category.id_comp _)]
  simp only [← Globular.comp_def, Globular.comp_assoc, F.mapUnit_right C.loose]
  rw [← F.mapGlobular_comp, Globular.comp_def, Globular.comp_def]
  exact (congrArg F.mapGlobular C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor).trans
    (F.mapGlobular_cellId C.loose)

/-- An oplax double functor whose unit comparison at `a` is invertible sends any companion of
`f : a ⟶ b` to a companion of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapCompanion (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnit b)
    (Category.comp_id _) (by rw [F.map_id, Category.comp_id])
  unit := vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit)
    (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _)
  unit_vcomp_counit := by exact mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact mapCompanion_unit_hcomp_counit F C

@[simp]
theorem mapCompanion_loose (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := (rfl)

@[simp]
theorem mapCompanion_counit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnit b)
        (Category.comp_id _) (by rw [F.map_id, Category.comp_id]) := (rfl)

@[simp]
theorem mapCompanion_unit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit)
        (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _) := (rfl)

/-- `F.mapGlobular` carries canonical comparisons between companions to canonical comparisons. -/
theorem mapGlobular_uniqueUpToIso_companion (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_counit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [← PseudoDoubleCategory.vcomp_assoc (F.mapGlobular (C₁.uniqueUpToIso C₂).hom)
      (F.mapCell C₂.counit) (F.mapUnit b) (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _) (by rw [F.map_id, Category.comp_id]),
    F.mapGlobular_vcomp, Companion.uniqueUpToIso_hom_vcomp_counit]

@[simp]
theorem mapCompanion_cast (F : OplaxDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h; simp

@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (id D).mapCompanion C = C :=
  Companion.ext_of_counit rfl (heq_of_eq (PseudoDoubleCategory.vcomp_id _))

@[simp]
theorem comp_mapCompanion (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit a)] [IsIsoCell (G.mapUnit (F.obj a))]
    (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion, comp, PrelaxDoubleFunctor.comp]
  rw [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, vcomp_cast_left,
    ← vcomp_assoc (G.mapCell (F.mapCell C.counit))
      (G.mapCell (F.mapUnit b)) (G.mapUnit (F.obj b))
      (f₁₂ := G.map (F.map f)) (g₁₂ := G.map (𝟙 (F.obj b)))
      (f₂₃ := 𝟙 (G.obj (F.obj b))) (g₂₃ := 𝟙 (G.obj (F.obj b)))
      (by simp) (by simp) (by simp) (by simp),
    ← G.mapCell_vcomp]

/-- On companions `C₁` and `C₂`, `F.mapComp` agrees with the canonical comparison between
`F.mapCompanion (C₁.comp C₂)` and `(F.mapCompanion C₁).comp (F.mapCompanion C₂)`. -/
theorem mapComp_companion_eq_uniqueUpToIso (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit a)] [IsIsoCell (F.mapUnit b)]
    (C₁ : Companion f) (C₂ : Companion g) :
    F.mapComp C₁.loose C₂.loose =
      (((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g)).uniqueUpToIso
        ((F.mapCompanion C₁).comp (F.mapCompanion C₂))).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_counit
    ((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g))
    ((F.mapCompanion C₁).comp (F.mapCompanion C₂)) (F.mapComp C₁.loose C₂.loose) ?_
  dsimp only [Companion.comp, mapCompanion, Companion.cast]
  have hcid : cellId (F.mapLoose C₂.loose) = vcomp (F.mapCell (cellId C₂.loose))
      (cellId (F.mapLoose C₂.loose)) (by rw [F.map_id, Category.comp_id])
      (by rw [F.map_id, Category.comp_id]) := by rw [F.mapCell_id, vcomp_cast_left, id_vcomp]
  rw [← vcomp_assoc (F.mapComp C₁.loose C₂.loose) _
      (vcomp (F.mapCell C₂.counit) (F.mapUnit c) _ _) (Category.id_comp _) (Category.id_comp _),
    ← vcomp_assoc (F.mapComp C₁.loose C₂.loose) (hcomp _ (cellId (F.mapLoose C₂.loose)))
      (leftUnitor (F.mapLoose C₂.loose)) (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    hcid, interchange (hf := Category.comp_id _) (hg := by rw [F.map_id, Category.comp_id])
      (hh := by rw [F.map_id, Category.comp_id]), ← Globular.whiskerRight_def,
    ← vcomp_assoc (F.mapComp C₁.loose C₂.loose)
      (hcomp (F.mapCell C₁.counit) (F.mapCell (cellId C₂.loose)))
      (Globular.whiskerRight (F.mapUnit b) (F.mapLoose C₂.loose))
      (f₂₃ := F.map f) (g₂₃ := 𝟙 (F.obj c)) (f₁₂₃ := F.map f) (g₁₂₃ := 𝟙 (F.obj c))
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
      (by rw [F.map_id, Category.comp_id]),
    ← F.mapComp_naturality C₁.counit (cellId C₂.loose),
    vcomp_assoc (F.mapCell (hcomp C₁.counit (cellId C₂.loose)))
      (F.mapComp (looseId b) C₂.loose) _ (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := 𝟙 (F.obj c)),
    vcomp_assoc (F.mapCell (hcomp C₁.counit (cellId C₂.loose))) _
      (leftUnitor (F.mapLoose C₂.loose)) (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := 𝟙 (F.obj c)),
    vcomp_assoc (F.mapComp (looseId b) C₂.loose) _ (leftUnitor (F.mapLoose C₂.loose))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    ← Globular.comp_def _ (leftUnitor (F.mapLoose C₂.loose)),
    ← Globular.comp_def (F.mapComp (looseId b) C₂.loose) _, F.mapUnit_left C₂.loose,
    vcomp_assoc (F.mapCell (hcomp C₁.counit (cellId C₂.loose)))
      (F.mapGlobular (leftUnitor C₂.loose)) (vcomp (F.mapCell C₂.counit) (F.mapUnit c) _ _)
      (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj c)) (f₁₂₃ := F.map f ≫ F.map g) (g₁₂₃ := 𝟙 (F.obj c)),
    ← vcomp_assoc (F.mapGlobular (leftUnitor C₂.loose)) (F.mapCell C₂.counit) (F.mapUnit c)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
      (by rw [F.map_id, Category.comp_id]),
    ← vcomp_assoc (F.mapCell (hcomp C₁.counit (cellId C₂.loose))) _ (F.mapUnit c)
      (f₁₂ := F.map f ≫ F.map g) (g₁₂ := 𝟙 (F.obj c)) (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj c))
      (f₁₂₃ := F.map f ≫ F.map g) (g₁₂₃ := 𝟙 (F.obj c)),
    F.mapGlobular_vcomp (leftUnitor C₂.loose) C₂.counit,
    vcomp_assoc (hcomp C₁.counit (cellId C₂.loose)) (leftUnitor C₂.loose) C₂.counit
      (f₁₂ := f) (g₁₂ := 𝟙 c) (f₂₃ := g) (g₂₃ := 𝟙 c),
    cast_vcomp, ← vcomp_cast_left _ (F.mapUnit c) (F.map_comp f g) (F.map_id c)
      (hf := Category.comp_id _) (hg := Category.id_comp _),
    F.cast_mapCell_vcomp (hcomp C₁.counit (cellId C₂.loose))
      (vcomp (leftUnitor C₂.loose) C₂.counit (Category.id_comp _) (Category.id_comp _))
      rfl (Category.id_comp _) (F.map_comp f g) (F.map_id c)]

instance isIsoCell_mapComp_companion (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit a)] [IsIsoCell (F.mapUnit b)]
    (C₁ : Companion f) (C₂ : Companion g) :
    IsIsoCell (F.mapComp C₁.loose C₂.loose) := by
  rw [F.mapComp_companion_eq_uniqueUpToIso C₁ C₂]
  exact (((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g)).uniqueUpToIso _).isIsoCell

private theorem mapConjoint_unit_vcomp_counit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) :
    vcomp
      (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell G.unit)
        (Category.id_comp _) (by rw [Iso.refl_inv, Category.id_comp, F.map_id]))
      (vcomp (F.mapCell G.counit) (F.mapUnit b) (by rw [F.map_id, Category.comp_id])
        (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  have hinv : vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapUnit a)
      (by simp) (by simp) = cellId (looseId (F.obj a)) := by
    have h := (IsIsoCell.toGlobularIso (F.mapUnit a)).inv_hom_id
    rw [IsIsoCell.toGlobularIso_hom] at h
    exact h
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell G.unit) (F.mapCell G.counit) (F.mapUnit b)
      (f₁₂ := F.map f) (g₁₂ := F.map f)
      (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := F.map f)
      (f₁₂₃ := F.map f) (g₁₂₃ := F.map f)
      (by rw [← F.map_comp, Category.comp_id]) (by rw [← F.map_comp, Category.id_comp])
      (by rw [F.map_id, Category.comp_id]) (Category.comp_id _),
    ← F.mapCell_vcomp G.unit G.counit (Category.comp_id f) (Category.id_comp f),
    G.unit_vcomp_counit,
    F.mapUnit_naturality f,
    PseudoDoubleCategory.vcomp_assoc_globular_left,
    hinv, PseudoDoubleCategory.id_vcomp]

private theorem mapConjoint_hcomp_aux (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) :
    hcomp (vcomp (F.mapCell G.counit) (F.mapUnit b) (by rw [F.map_id, Category.comp_id])
        (Category.comp_id _))
      (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell G.unit)
        (Category.id_comp _) (by rw [Iso.refl_inv, Category.id_comp, F.map_id])) =
      vcomp (vcomp (Globular.whiskerLeft (F.mapLoose G.loose)
            (IsIsoCell.toGlobularIso (F.mapUnit a)).inv)
          (hcomp (F.mapCell G.counit) (F.mapCell G.unit))
          (Category.id_comp _) (by rw [Category.id_comp, F.map_id]))
        (Globular.whiskerRight (F.mapUnit b) (F.mapLoose G.loose))
        (by rw [F.map_id, Category.comp_id]) (Category.comp_id _) := by
  have h1 : vcomp (F.mapCell G.counit) (F.mapUnit b) (by rw [F.map_id, Category.comp_id])
      (Category.comp_id _) =
      vcomp (vcomp (cellId (F.mapLoose G.loose)) (F.mapCell G.counit)
          (Category.id_comp _) (Category.id_comp _))
        (F.mapUnit b) (by rw [F.map_id, Category.comp_id]) (Category.comp_id _) := by
    rw [id_vcomp]
  have h2 : vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell G.unit)
      (Category.id_comp _) (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) =
      vcomp (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell G.unit) _ _)
        (cellId (F.mapLoose G.loose)) (Category.comp_id _) (Category.comp_id _) :=
    (vcomp_id _).symm
  have hmid : hcomp (vcomp (cellId (F.mapLoose G.loose)) (F.mapCell G.counit)
        (Category.id_comp _) (Category.id_comp _))
      (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell G.unit)
        (Category.id_comp _) (by rw [Iso.refl_inv, Category.id_comp, F.map_id])) =
      vcomp (hcomp (cellId (F.mapLoose G.loose)) (IsIsoCell.toGlobularIso (F.mapUnit a)).inv)
        (hcomp (F.mapCell G.counit) (F.mapCell G.unit))
        (Category.id_comp _) (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) :=
    interchange _ _ _ _ _ _ _
  rw [h1, h2, interchange (f'' := 𝟙 (F.obj b)) (g'' := F.map f) (h'' := 𝟙 (F.obj a))
      (hf := by rw [F.map_id, Category.comp_id])
      (hg := Category.comp_id _) (hh := Category.comp_id _),
    hmid, ← Globular.whiskerRight_def, ← Globular.whiskerLeft_def]

private theorem mapConjoint_counit_hcomp_unit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) :
    vcomp (vcomp (rightUnitorInv (F.mapLoose G.loose))
        (hcomp (vcomp (F.mapCell G.counit) (F.mapUnit b)
            (by rw [F.map_id, Category.comp_id]) (Category.comp_id _))
          (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell G.unit)
            (Category.id_comp _) (by rw [Iso.refl_inv, Category.id_comp, F.map_id])))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose G.loose)) (Category.comp_id _)
      (Category.comp_id _) = cellId (F.mapLoose G.loose) := by
  rw [mapConjoint_hcomp_aux,
    vcomp_assoc_globular_left (rightUnitorInv (F.mapLoose G.loose))
      (vcomp (Globular.whiskerLeft (F.mapLoose G.loose) (IsIsoCell.toGlobularIso (F.mapUnit a)).inv)
        (hcomp (F.mapCell G.counit) (F.mapCell G.unit))
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id])) _,
    vcomp_assoc_globular_left (rightUnitorInv (F.mapLoose G.loose))
      (Globular.whiskerLeft (F.mapLoose G.loose) (IsIsoCell.toGlobularIso (F.mapUnit a)).inv) _,
    ← Globular.comp_def (rightUnitorInv (F.mapLoose G.loose)) _,
    F.rightUnitorInv_vcomp_whiskerLeft_inv G.loose, Globular.comp_def,
    vcomp_assoc (F.mapGlobular (rightUnitorInv G.loose))
      (F.mapComp G.loose (looseId a)) (hcomp (F.mapCell G.counit) (F.mapCell G.unit))
      (f₂₃ := F.map (𝟙 b)) (g₂₃ := F.map (𝟙 a)),
    ← F.mapComp_naturality G.counit G.unit,
    vcomp_assoc_globular_left _ (F.mapCell (hcomp G.counit G.unit)) _, F.mapGlobular_vcomp,
    F.mapCell_globular, vcomp_cast_left,
    vcomp_assoc (F.mapGlobular (vcomp (rightUnitorInv G.loose) (hcomp G.counit G.unit)
        (Category.id_comp _) (Category.id_comp _)))
      (F.mapComp (looseId b) G.loose)
      (Globular.whiskerRight (F.mapUnit b) (F.mapLoose G.loose))
      (by simp) (by simp) (Category.id_comp _) (Category.id_comp _)
      (by simp) (by simp) (Category.id_comp _) (Category.id_comp _)]
  simp only [← Globular.comp_def, Globular.comp_assoc, F.mapUnit_left G.loose]
  rw [← F.mapGlobular_comp, Globular.comp_def, Globular.comp_def]
  exact (congrArg F.mapGlobular G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor).trans
    (F.mapGlobular_cellId G.loose)

/-- An oplax double functor whose unit comparison at `a` is invertible sends any conjoint of
`f : a ⟶ b` to a conjoint of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapConjoint (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose G.loose
  counit := vcomp (F.mapCell G.counit) (F.mapUnit b)
    (by rw [F.map_id, Category.comp_id]) (Category.comp_id _)
  unit := vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell G.unit)
    (Category.id_comp _) (by rw [Iso.refl_inv, Category.id_comp, F.map_id])
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F G
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_counit_hcomp_unit F G

@[simp]
theorem mapConjoint_loose (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := (rfl)

@[simp]
theorem mapConjoint_counit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) :
    (F.mapConjoint G).counit =
      vcomp (F.mapCell G.counit) (F.mapUnit b)
        (by rw [F.map_id, Category.comp_id]) (Category.comp_id _) := (rfl)

@[simp]
theorem mapConjoint_unit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) :
    (F.mapConjoint G).unit =
      vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell G.unit)
        (Category.id_comp _) (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) := (rfl)

/-- `F.mapGlobular` carries canonical comparisons between conjoints to canonical comparisons. -/
theorem mapGlobular_uniqueUpToIso_conjoint (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_counit (F.mapConjoint G₁) (F.mapConjoint G₂) _ ?_
  dsimp only [mapConjoint]
  rw [← PseudoDoubleCategory.vcomp_assoc (F.mapGlobular (G₁.uniqueUpToIso G₂).hom)
      (F.mapCell G₂.counit) (F.mapUnit b) (Category.id_comp _) (Category.id_comp _)
      (by rw [F.map_id, Category.comp_id]) (Category.comp_id _),
    F.mapGlobular_vcomp, Conjoint.uniqueUpToIso_hom_vcomp_counit]

@[simp]
theorem mapConjoint_cast (F : OplaxDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by
  subst h; simp

@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (id D).mapConjoint G = G :=
  Conjoint.ext_of_counit rfl (heq_of_eq (PseudoDoubleCategory.vcomp_id _))

@[simp]
theorem comp_mapConjoint (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit a)] [IsIsoCell (G.mapUnit (F.obj a))]
    (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_counit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint, comp, PrelaxDoubleFunctor.comp]
  rw [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, vcomp_cast_left,
    ← vcomp_assoc (G.mapCell (F.mapCell C.counit))
      (G.mapCell (F.mapUnit b)) (G.mapUnit (F.obj b))
      (f₁₂ := G.map (𝟙 (F.obj b))) (g₁₂ := G.map (F.map f))
      (f₂₃ := 𝟙 (G.obj (F.obj b))) (g₂₃ := 𝟙 (G.obj (F.obj b)))
      (by simp) (by simp) (by simp) (by simp),
    ← G.mapCell_vcomp]

/-- On conjoints `G₁` and `G₂`, `F.mapComp` (in contravariant order) agrees with the canonical
comparison between `F.mapConjoint (G₁.comp G₂)` and
`(F.mapConjoint G₁).comp (F.mapConjoint G₂)`. -/
theorem mapComp_conjoint_eq_uniqueUpToIso (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit a)] [IsIsoCell (F.mapUnit b)]
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    F.mapComp G₂.loose G₁.loose =
      (((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g)).uniqueUpToIso
        ((F.mapConjoint G₁).comp (F.mapConjoint G₂))).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_counit
    ((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g))
    ((F.mapConjoint G₁).comp (F.mapConjoint G₂)) (F.mapComp G₂.loose G₁.loose) ?_
  dsimp only [Conjoint.comp, mapConjoint, Conjoint.cast]
  have hcid : cellId (F.mapLoose G₂.loose) = vcomp (F.mapCell (cellId G₂.loose))
      (cellId (F.mapLoose G₂.loose)) (by rw [F.map_id, Category.comp_id])
      (by rw [F.map_id, Category.comp_id]) := by rw [F.mapCell_id, vcomp_cast_left, id_vcomp]
  rw [← vcomp_assoc (F.mapComp G₂.loose G₁.loose) _
      (vcomp (F.mapCell G₂.counit) (F.mapUnit c) _ _) (Category.id_comp _) (Category.id_comp _),
    ← vcomp_assoc (F.mapComp G₂.loose G₁.loose) (hcomp (cellId (F.mapLoose G₂.loose)) _)
      (rightUnitor (F.mapLoose G₂.loose)) (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    hcid, interchange (hf := by rw [F.map_id, Category.comp_id])
      (hg := by rw [F.map_id, Category.comp_id]) (hh := Category.comp_id _),
    ← Globular.whiskerLeft_def,
    ← vcomp_assoc (F.mapComp G₂.loose G₁.loose)
      (hcomp (F.mapCell (cellId G₂.loose)) (F.mapCell G₁.counit))
      (Globular.whiskerLeft (F.mapLoose G₂.loose) (F.mapUnit b))
      (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := F.map f) (f₁₂₃ := 𝟙 (F.obj c)) (g₁₂₃ := F.map f)
      (Category.id_comp _) (Category.id_comp _)
      (by rw [F.map_id, Category.comp_id]) (Category.comp_id _),
    ← F.mapComp_naturality (cellId G₂.loose) G₁.counit,
    vcomp_assoc (F.mapCell (hcomp (cellId G₂.loose) G₁.counit))
      (F.mapComp G₂.loose (looseId b)) _ (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := 𝟙 (F.obj b)),
    vcomp_assoc (F.mapCell (hcomp (cellId G₂.loose) G₁.counit)) _
      (rightUnitor (F.mapLoose G₂.loose)) (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := 𝟙 (F.obj b)),
    vcomp_assoc (F.mapComp G₂.loose (looseId b)) _ (rightUnitor (F.mapLoose G₂.loose))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    ← Globular.comp_def _ (rightUnitor (F.mapLoose G₂.loose)),
    ← Globular.comp_def (F.mapComp G₂.loose (looseId b)) _, F.mapUnit_right G₂.loose,
    vcomp_assoc (F.mapCell (hcomp (cellId G₂.loose) G₁.counit))
      (F.mapGlobular (rightUnitor G₂.loose)) (vcomp (F.mapCell G₂.counit) (F.mapUnit c) _ _)
      (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := F.map g) (f₁₂₃ := 𝟙 (F.obj c)) (g₁₂₃ := F.map f ≫ F.map g),
    ← vcomp_assoc (F.mapGlobular (rightUnitor G₂.loose)) (F.mapCell G₂.counit) (F.mapUnit c)
      (Category.id_comp _) (Category.id_comp _) (by rw [F.map_id, Category.comp_id])
      (Category.comp_id _),
    ← vcomp_assoc (F.mapCell (hcomp (cellId G₂.loose) G₁.counit)) _ (F.mapUnit c)
      (f₁₂ := 𝟙 (F.obj c)) (g₁₂ := F.map f ≫ F.map g) (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := F.map g)
      (f₁₂₃ := 𝟙 (F.obj c)) (g₁₂₃ := F.map f ≫ F.map g),
    F.mapGlobular_vcomp (rightUnitor G₂.loose) G₂.counit,
    vcomp_assoc (hcomp (cellId G₂.loose) G₁.counit) (rightUnitor G₂.loose) G₂.counit
      (f₁₂ := 𝟙 c) (g₁₂ := f) (f₂₃ := 𝟙 c) (g₂₃ := g),
    cast_vcomp, ← vcomp_cast_left _ (F.mapUnit c) (F.map_id c) (F.map_comp f g)
      (hf := Category.id_comp _) (hg := Category.comp_id _),
    F.cast_mapCell_vcomp (hcomp (cellId G₂.loose) G₁.counit)
      (vcomp (rightUnitor G₂.loose) G₂.counit (Category.id_comp _) (Category.id_comp _))
      (Category.id_comp _) rfl (F.map_id c) (F.map_comp f g)]

instance isIsoCell_mapComp_conjoint (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit a)] [IsIsoCell (F.mapUnit b)]
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    IsIsoCell (F.mapComp G₂.loose G₁.loose) := by
  rw [F.mapComp_conjoint_eq_uniqueUpToIso G₁ G₂]
  exact (((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g)).uniqueUpToIso _).isIsoCell

end OplaxDoubleFunctor

end TauCeti
