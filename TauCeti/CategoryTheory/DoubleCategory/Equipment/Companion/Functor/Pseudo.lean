/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Preservation of companions and conjoints by pseudo double functors

A pseudo double functor `F : PseudoDoubleFunctor D E` sends any companion `C : Companion f` of
`f : a ⟶ b` to a companion `F.mapCompanion C : Companion (F.map f)` and any conjoint
`G : Conjoint f` to a conjoint `F.mapConjoint G : Conjoint (F.map f)`, agreeing with both
`F.toLax` and `F.toOplax`.

## Main declarations

* `TauCeti.PseudoDoubleFunctor.mapCompanion` and `TauCeti.PseudoDoubleFunctor.mapConjoint`:
  preservation of companions and conjoints with `toLax`/`toOplax`, `id`, and `comp` laws.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §6.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem toLax_mapUnit_inv (F : PseudoDoubleFunctor D E) (a : D) :
    (IsIsoCell.toGlobularIso (F.toLax.mapUnit a)).inv = (F.mapUnit a).inv := by
  have h : vcomp (F.mapUnit a).hom (IsIsoCell.toGlobularIso (F.toLax.mapUnit a)).inv
      (Category.id_comp _) (Category.comp_id _) = cellId (looseId (F.obj a)) := by
    have h0 := (IsIsoCell.toGlobularIso (F.toLax.mapUnit a)).hom_inv_id
    rw [IsIsoCell.toGlobularIso_hom] at h0
    exact h0
  exact ((F.mapUnit a).inv_eq_of_vcomp_eq_id _ h).symm

private theorem mapCompanion_unit_vcomp_counit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (C : Companion f) :
    vcomp
      (vcomp (F.mapUnit a).hom (F.mapCell C.unit) (by simp [F.map_id]) (by simp))
      (vcomp (F.mapCell C.counit) (F.mapUnit b).inv (by simp) (by simp [F.map_id]))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  have h := (F.toLax.mapCompanion C).unit_vcomp_counit
  dsimp only [LaxDoubleFunctor.mapCompanion] at h
  rw [toLax_mapUnit_inv] at h
  dsimp only [toLax, PrelaxDoubleFunctor.toFunctor] at h
  simpa [toLax_mapUnit] using h

private theorem mapCompanion_unit_hcomp_counit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (C : Companion f) :
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapUnit a).hom (F.mapCell C.unit)
            (f'' := 𝟙 (F.obj a)) (g'' := F.map f) (by simp [F.map_id]) (by simp))
          (vcomp (F.mapCell C.counit) (F.mapUnit b).inv
            (f'' := F.map f) (g'' := 𝟙 (F.obj b)) (by simp) (by simp [F.map_id])))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.comp_id _) (Category.comp_id _) =
      cellId (F.mapLoose C.loose) := by
  have h := (F.toLax.mapCompanion C).leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor
  dsimp only [LaxDoubleFunctor.mapCompanion] at h
  rw [toLax_mapUnit_inv] at h
  dsimp only [toLax, PrelaxDoubleFunctor.toFunctor] at h
  simpa [toLax_mapUnit] using h

/-- A pseudo double functor sends any companion of `f : a ⟶ b` to a companion of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] def mapCompanion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnit b).inv (by simp) (by simp [F.map_id])
  unit := vcomp (F.mapUnit a).hom (F.mapCell C.unit) (by simp [F.map_id]) (by simp)
  unit_vcomp_counit := by exact mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact mapCompanion_unit_hcomp_counit F C

@[simp]
theorem mapCompanion_loose (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := (rfl)

@[simp]
theorem mapCompanion_counit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnit b).inv (by simp) (by simp [F.map_id]) := (rfl)

@[simp]
theorem mapCompanion_unit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (F.mapUnit a).hom (F.mapCell C.unit) (by simp [F.map_id]) (by simp) := (rfl)

@[simp]
theorem toLax_mapCompanion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.toLax.mapCompanion C = F.mapCompanion C :=
  Companion.ext_of_unit rfl (heq_of_eq rfl)

@[simp]
theorem toOplax_mapCompanion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (C : Companion f) :
    F.toOplax.mapCompanion C = F.mapCompanion C :=
  Companion.ext_of_counit rfl (heq_of_eq rfl)

/-- `F.mapGlobular` carries canonical comparisons between companions to canonical comparisons. -/
theorem mapGlobular_uniqueUpToIso_companion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a).hom (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map f),
    F.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
    ← F.mapCell_vcomp C₁.unit (C₁.uniqueUpToIso C₂).hom (Category.comp_id _) (Category.comp_id _),
    Companion.unit_vcomp_uniqueUpToIso_hom]

@[simp]
theorem mapCompanion_cast (F : PseudoDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h; simp

@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (id D).mapCompanion C = C := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion, id, PrelaxDoubleFunctor.id]
  simp

@[simp]
theorem comp_mapCompanion (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion, comp, PrelaxDoubleFunctor.comp]
  simp only [CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom]
  rw [PrelaxDoubleFunctor.mapGlobular_def, vcomp_cast_right,
    vcomp_assoc (G.mapUnit (F.obj a)).hom (G.mapCell (F.mapUnit a).hom)
      (G.mapCell (F.mapCell C.unit))
      (f₁₂ := 𝟙 (G.obj (F.obj a))) (g₁₂ := 𝟙 (G.obj (F.obj a))) (f₂₃ := G.map (𝟙 (F.obj a)))
      (g₂₃ := G.map (F.map f)) (by simp) (by simp) (by simp) (by simp), ← G.mapCell_vcomp]

private theorem mapConjoint_unit_vcomp_counit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (G : Conjoint f) :
    vcomp
      (vcomp (F.mapUnit a).hom (F.mapCell G.unit) (by simp) (by simp [F.map_id]))
      (vcomp (F.mapCell G.counit) (F.mapUnit b).inv (by simp [F.map_id]) (by simp))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  have h := (F.toLax.mapConjoint G).unit_vcomp_counit
  dsimp only [LaxDoubleFunctor.mapConjoint] at h
  rw [toLax_mapUnit_inv] at h
  dsimp only [toLax, PrelaxDoubleFunctor.toFunctor] at h
  simpa [toLax_mapUnit] using h

private theorem mapConjoint_counit_hcomp_unit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (G : Conjoint f) :
    vcomp (vcomp (rightUnitorInv (F.mapLoose G.loose))
        (hcomp
          (vcomp (F.mapCell G.counit) (F.mapUnit b).inv
            (f'' := 𝟙 (F.obj b)) (g'' := F.map f) (by simp [F.map_id]) (by simp))
          (vcomp (F.mapUnit a).hom (F.mapCell G.unit)
            (f'' := F.map f) (g'' := 𝟙 (F.obj a)) (by simp) (by simp [F.map_id])))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose G.loose)) (Category.comp_id _) (Category.comp_id _) =
      cellId (F.mapLoose G.loose) := by
  have h := (F.toLax.mapConjoint G).rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor
  dsimp only [LaxDoubleFunctor.mapConjoint] at h
  rw [toLax_mapUnit_inv] at h
  dsimp only [toLax, PrelaxDoubleFunctor.toFunctor] at h
  simpa [toLax_mapUnit] using h

/-- A pseudo double functor sends any conjoint of `f : a ⟶ b` to a conjoint of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] def mapConjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (G : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose G.loose
  counit := vcomp (F.mapCell G.counit) (F.mapUnit b).inv (by simp [F.map_id]) (by simp)
  unit := vcomp (F.mapUnit a).hom (F.mapCell G.unit) (by simp) (by simp [F.map_id])
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F G
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_counit_hcomp_unit F G

@[simp]
theorem mapConjoint_loose (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := (rfl)

@[simp]
theorem mapConjoint_counit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).counit =
      vcomp (F.mapCell G.counit) (F.mapUnit b).inv (by simp [F.map_id]) (by simp) := (rfl)

@[simp]
theorem mapConjoint_unit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).unit =
      vcomp (F.mapUnit a).hom (F.mapCell G.unit) (by simp) (by simp [F.map_id]) := (rfl)

@[simp]
theorem toLax_mapConjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    F.toLax.mapConjoint G = F.mapConjoint G :=
  Conjoint.ext_of_unit rfl (heq_of_eq rfl)

@[simp]
theorem toOplax_mapConjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    F.toOplax.mapConjoint G = F.mapConjoint G :=
  Conjoint.ext_of_counit rfl (heq_of_eq rfl)

/-- `F.mapGlobular` carries canonical comparisons between conjoints to canonical comparisons. -/
theorem mapGlobular_uniqueUpToIso_conjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ ?_
  dsimp only [mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a).hom (F.mapCell G₁.unit)
      (F.mapGlobular (G₁.uniqueUpToIso G₂).hom) (f₂₃ := F.map f) (g₂₃ := F.map (𝟙 a)),
    F.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
    ← F.mapCell_vcomp G₁.unit (G₁.uniqueUpToIso G₂).hom (Category.comp_id _) (Category.comp_id _),
    Conjoint.unit_vcomp_uniqueUpToIso_hom]

@[simp]
theorem mapConjoint_cast (F : PseudoDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by
  subst h; simp

@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (id D).mapConjoint G = G := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint, id, PrelaxDoubleFunctor.id]
  simp

@[simp]
theorem comp_mapConjoint (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint, comp, PrelaxDoubleFunctor.comp]
  simp only [CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom]
  rw [PrelaxDoubleFunctor.mapGlobular_def, vcomp_cast_right,
    vcomp_assoc (G.mapUnit (F.obj a)).hom (G.mapCell (F.mapUnit a).hom)
      (G.mapCell (F.mapCell C.unit))
      (f₁₂ := 𝟙 (G.obj (F.obj a))) (g₁₂ := 𝟙 (G.obj (F.obj a))) (f₂₃ := G.map (F.map f))
      (g₂₃ := G.map (𝟙 (F.obj a))) (by simp) (by simp) (by simp) (by simp), ← G.mapCell_vcomp]

end PseudoDoubleFunctor

end TauCeti
