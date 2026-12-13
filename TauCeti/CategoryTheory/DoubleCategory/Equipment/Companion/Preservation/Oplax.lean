/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax

/-!
# Preservation of companions and conjoints by normal oplax double functors

A normal oplax double functor `F : OplaxDoubleFunctor D E` (`[F.IsNormal]`) carries a companion
`C : Companion f` of a tight arrow `f : a ⟶ b` to a companion `F.mapCompanion C` of `F.map f`,
whose unit and counit are obtained by composing `F.mapCell C.unit` and `F.mapCell C.counit` with
`(F.mapUnitIso a).inv` and `F.mapUnit b`. Dually, `F` carries a conjoint `C : Conjoint f` to a
conjoint `F.mapConjoint C` of `F.map f`. Moreover, `F.mapComp` on a pair of companions (or
conjoints) coincides with the canonical `uniqueUpToIso` comparison and is therefore invertible.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6 (paragraph after Example 6.4).
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Normal oplax double functors -/

namespace OplaxDoubleFunctor

section Companion

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapCompanion_unit_vcomp_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp
      (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (F.mapUnit b)
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  calc
    vcomp
        (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
          ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
        (vcomp (F.mapCell C.counit) (F.mapUnit b)
          (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
        (Category.id_comp _) (Category.comp_id _)
      = vcomp (F.mapUnitIso a).inv
          (vcomp (vcomp (F.mapCell C.unit) (F.mapCell C.counit)
              (by rw [F.map_id, Category.id_comp]) (by rw [F.map_id, Category.comp_id]))
            (F.mapUnit b) (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
        rw [vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit) _ (f₂₃ := F.map f) (g₂₃ := F.map f),
          ← vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnit b)
            (f₁₂ := F.map f) (g₁₂ := F.map f)]
    _ = vcomp (F.mapUnitIso a).inv
          (vcomp (F.mapCell (unitCell f)) (F.mapUnit b) (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
        rw [← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f),
          C.unit_vcomp_counit]
    _ = vcomp (vcomp (F.mapUnitIso a).inv (F.mapUnit a) (Category.id_comp _) (Category.id_comp _))
          (unitCell (F.map f)) (Category.id_comp _) (Category.id_comp _) := by
        rw [F.mapUnit_naturality f,
          ← vcomp_assoc (F.mapUnitIso a).inv (F.mapUnit a) (unitCell (F.map f))
            (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj a))]
    _ = unitCell (F.map f) := by
        rw [← F.mapUnitIso_hom a, (F.mapUnitIso a).inv_hom_id, id_vcomp]

private theorem mapCompanion_hcomp_unit_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
            ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (F.mapUnit b)
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  -- 1. Factor `hcomp` of pasted unit/counit into whiskered `mapUnitIso` / `mapUnit` cells.
  rw [hcomp_vcomp_globular_left_right (F.mapUnitIso a).inv (F.mapCell C.unit) (F.mapCell C.counit)
      (F.mapUnit b) ((Category.id_comp _).trans (F.map_id a))
      ((Category.comp_id _).trans (F.map_id b))]
  calc
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose)) (vcomp (vcomp
        (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose C.loose))
        (hcomp (F.mapCell C.unit) (F.mapCell C.counit)) _ _) (Globular.whiskerLeft
        (F.mapLoose C.loose) (F.mapUnit b)) _ _) (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _)
      -- 2. Reassociate left unitor against mapUnitIso.inv and pull F.mapComp past hcomp.
      = vcomp (F.mapGlobular (leftUnitorInv C.loose)) (vcomp (F.mapCell (hcomp C.unit C.counit))
          (F.mapGlobular (rightUnitor C.loose)) ((Category.comp_id _).trans (F.map_id a))
          ((Category.comp_id _).trans (F.map_id b))) (Category.id_comp _) (Category.id_comp _) := by
        rw [vcomp_assoc (leftUnitorInv _) _ (rightUnitor _) (f₂₃ := 𝟙 (F.obj a))
            (g₂₃ := 𝟙 (F.obj b)),
          vcomp_assoc _ (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))
            (rightUnitor _) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj b)),
          vcomp_assoc (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose C.loose))
            (hcomp (F.mapCell C.unit) (F.mapCell C.counit)) _ (f₂₃ := 𝟙 (F.obj a))
            (g₂₃ := 𝟙 (F.obj b)),
          ← vcomp_assoc (leftUnitorInv _) (Globular.whiskerRight _ _) _ (f₁₂ := 𝟙 (F.obj a))
            (g₁₂ := 𝟙 (F.obj b)),
          vcomp_eq_of_globular _ _ _ _ (F.leftUnitorInv_comp_whiskerRight_mapUnitIso_inv C.loose),
          vcomp_assoc (F.mapGlobular (leftUnitorInv C.loose)) (F.mapComp (looseId a) C.loose) _
            (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj b)),
          ← vcomp_assoc (F.mapComp (looseId a) C.loose) (hcomp (F.mapCell C.unit)
            (F.mapCell C.counit)) _ (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b)),
          ← F.mapComp_naturality C.unit C.counit, vcomp_assoc (F.mapCell (hcomp C.unit C.counit))
            (F.mapComp C.loose (looseId b)) _ (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj b)),
          ← vcomp_assoc (F.mapComp C.loose (looseId b)) (Globular.whiskerLeft (F.mapLoose C.loose)
            (F.mapUnit b)) (rightUnitor (F.mapLoose C.loose)) (f₁₂ := 𝟙 (F.obj a))
            (g₁₂ := 𝟙 (F.obj b)),
          vcomp_globular_right_eq _ _ _ _ (F.mapUnit_right C.loose), vcomp_cast_right]
      -- 3. Collapse via the companion triangle identity.
    _ = cellId (F.mapLoose C.loose) := by
        rw [← vcomp_assoc (F.mapGlobular (leftUnitorInv C.loose)) (F.mapCell _) (F.mapGlobular _)
            (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b)),
          F.mapGlobular_vcomp, F.mapGlobular_def, vcomp_cast_right,
          ← F.cast_mapCell_vcomp _ _ (Category.comp_id _) (Category.comp_id _) (F.map_id _)
            (F.map_id _), C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor,
          F.mapCell_id, Cell.cast_cast, Cell.cast_rfl]

/-- A normal oplax double functor preserves companions of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.mapCompanion C).loose`.
@[expose] noncomputable def mapCompanion (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnit b)
    (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
  unit := vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
    ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
  unit_vcomp_counit := by exact mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact mapCompanion_hcomp_unit_counit F C

@[simp]
theorem mapCompanion_loose (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose :=
  rfl

@[simp]
theorem mapCompanion_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) :=
  (rfl)

@[simp]
theorem mapCompanion_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnit b)
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) :=
  (rfl)

@[simp]
theorem mapCompanion_cast (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h
  simp

/-- Preserving companions sends canonical comparisons to canonical comparisons. -/
@[simp]
theorem mapGlobular_companion_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map f),
    PrelaxDoubleFunctor.vcomp_mapGlobular, Companion.unit_vcomp_uniqueUpToIso_hom]

/-- The canonical comparison between `F.mapCompanion (Companion.id a)` and `Companion.id (F.obj a)`
is `F.mapUnit a`. -/
@[simp]
theorem mapCompanion_id_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    ((F.mapCompanion (Companion.id a)).uniqueUpToIso
        ((Companion.id (F.obj a)).cast (F.map_id a).symm)).hom =
      F.mapUnit a := by
  refine (Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion (Companion.id a))
    ((Companion.id (F.obj a)).cast (F.map_id a).symm) (F.mapUnit a) ?_).symm
  dsimp only [mapCompanion, Companion.id, Companion.cast]
  rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (cellId (F.mapLoose (looseId a)))
      (F.mapUnit a) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj a)),
    PseudoDoubleCategory.id_vcomp, ← F.mapUnitIso_hom a, Cell.eq_cast_iff_heq]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _
    (Category.comp_id _) (Category.comp_id _)).trans (heq_of_eq (F.mapUnitIso a).inv_hom_id)

private theorem mapCompanion_comp_interchange (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g)
    {f'' : F.obj a ⟶ F.obj a} {g'' : F.obj b ⟶ F.obj c}
    (hf : 𝟙 (F.obj a) ≫ F.map (𝟙 a) = f'') (hg : 𝟙 (F.obj b) ≫ F.map g = g'') :
    vcomp
      (hcomp (cellId (F.mapLoose C₁.loose)) (F.mapUnitIso b).inv)
      (hcomp ((cellId (F.mapLoose C₁.loose)).cast (F.map_id a).symm (F.map_id b).symm)
        (F.mapCell C₂.unit)) hf hg =
    (hcomp (cellId (F.mapLoose C₁.loose))
      (vcomp (F.mapUnitIso b).inv (F.mapCell C₂.unit)
        ((Category.id_comp _).trans (F.map_id b)) (Category.id_comp _))).cast
      (by rw [← hf, Category.id_comp, F.map_id]) (by rw [← hg, Category.id_comp]) := by
  obtain rfl : f'' = 𝟙 (F.obj a) := by rw [← hf, Category.id_comp, F.map_id]
  obtain rfl : g'' = F.map g := by rw [← hg, Category.id_comp]
  simp only [Cell.cast_rfl]
  have h2 :
      vcomp (cellId (F.mapLoose C₁.loose))
        ((cellId (F.mapLoose C₁.loose)).cast (F.map_id a).symm (F.map_id b).symm)
        ((Category.id_comp _).trans (F.map_id a)) ((Category.id_comp _).trans (F.map_id b)) =
      cellId (F.mapLoose C₁.loose) := by
    rw [PseudoDoubleCategory.vcomp_cast_right, PseudoDoubleCategory.id_vcomp]
  calc
    vcomp
        (hcomp (cellId (F.mapLoose C₁.loose)) (F.mapUnitIso b).inv)
        (hcomp ((cellId (F.mapLoose C₁.loose)).cast (F.map_id a).symm (F.map_id b).symm)
          (F.mapCell C₂.unit))
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
      = hcomp
          (vcomp (cellId (F.mapLoose C₁.loose))
            ((cellId (F.mapLoose C₁.loose)).cast (F.map_id a).symm (F.map_id b).symm)
            ((Category.id_comp _).trans (F.map_id a))
            ((Category.id_comp _).trans (F.map_id b)))
          (vcomp (F.mapUnitIso b).inv (F.mapCell C₂.unit)
            ((Category.id_comp _).trans (F.map_id b)) (Category.id_comp _)) := by
          rw [PseudoDoubleCategory.interchange]
    _ = _ := by rw [h2]

/-- Under a normal oplax double functor, the composition comparison `F.mapComp` on two companions
is the canonical comparison isomorphism between `F.mapCompanion (C₁.comp C₂)` and
`(F.mapCompanion C₁).comp (F.mapCompanion C₂)`. -/
theorem mapCompanion_comp_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g) :
    ((F.mapCompanion (C₁.comp C₂)).uniqueUpToIso
        (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).cast (F.map_comp f g).symm)).hom =
      F.mapComp C₁.loose C₂.loose := by
  refine (Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion (C₁.comp C₂))
    (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).cast (F.map_comp f g).symm)
    (F.mapComp C₁.loose C₂.loose) ?_).symm
  dsimp only [mapCompanion, Companion.comp, Companion.cast]
  calc
    vcomp (vcomp (F.mapUnitIso a).inv (F.mapCell (vcomp (vcomp C₁.unit (rightUnitorInv C₁.loose)
            (Category.comp_id _) (Category.comp_id _)) (hcomp (cellId C₁.loose) C₂.unit)
          (Category.id_comp _) rfl)) ((Category.id_comp _).trans (F.map_id a))
        (Category.id_comp _)) (F.mapComp C₁.loose C₂.loose) (Category.comp_id _) _
      -- 1. Expand `F.mapCell_vcomp` and pull `F.mapComp` past `hcomp`.
      = vcomp (F.mapUnitIso a).inv (vcomp (F.mapCell C₁.unit) (vcomp (vcomp (F.mapGlobular
            (rightUnitorInv C₁.loose)) (F.mapComp C₁.loose (looseId b)) ((Category.id_comp _).trans
              (F.map_id a).symm) ((Category.id_comp _).trans (F.map_id b).symm))
          (hcomp (F.mapCell (cellId C₁.loose)) (F.mapCell C₂.unit))
          (by rw [← F.map_comp, Category.comp_id]) (by rw [F.map_id, Category.id_comp] :
            F.map (𝟙 b) ≫ F.map g = _)) (by rw [← F.map_comp, Category.comp_id])
        (F.map_comp f g).symm) ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) := by
        rw [vcomp_assoc (F.mapUnitIso a).inv _ (F.mapComp C₁.loose C₂.loose) (f₂₃ := F.map (𝟙 a))
            (g₂₃ := F.map (f ≫ g)), F.mapCell_vcomp, F.mapCell_vcomp,
          vcomp_assoc (F.mapCell C₁.unit) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g),
          vcomp_assoc (F.mapCell C₁.unit) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g),
          vcomp_assoc (F.mapCell (rightUnitorInv C₁.loose)) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g),
          F.mapComp_naturality (cellId C₁.loose) C₂.unit, ← vcomp_assoc (F.mapCell
            (rightUnitorInv C₁.loose)) (F.mapComp _ _) _ (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b)),
          F.mapCell_globular (rightUnitorInv C₁.loose), vcomp_cast_left]
      -- 2. Apply right-unit coherence and interchange `(F.mapUnitIso b).inv` into `C₂.unit`.
    _ = vcomp (vcomp (vcomp (F.mapUnitIso a).inv (F.mapCell C₁.unit) ((Category.id_comp _).trans
            (F.map_id a)) (Category.id_comp _)) (rightUnitorInv (F.mapLoose C₁.loose))
          (Category.comp_id _) (Category.comp_id _)) (hcomp (cellId (F.mapLoose C₁.loose))
          (vcomp (F.mapUnitIso b).inv (F.mapCell C₂.unit) ((Category.id_comp _).trans
            (F.map_id b)) (Category.id_comp _))) (Category.id_comp _) (F.map_comp f g).symm := by
        rw [vcomp_eq_of_globular _ _ _ _ (F.rightUnitorInv_comp_whiskerLeft_mapUnitIso_inv
            C₁.loose).symm, vcomp_assoc (rightUnitorInv (F.mapLoose C₁.loose))
            (Globular.whiskerLeft (F.mapLoose C₁.loose) (F.mapUnitIso b).inv) _
            (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := F.map g), F.mapCell_id, Globular.whiskerLeft_def,
          mapCompanion_comp_interchange F C₁ C₂, vcomp_cast_right, ← vcomp_assoc
            (F.mapCell C₁.unit) (rightUnitorInv (F.mapLoose C₁.loose)) _ (f₁₂ := F.map (𝟙 a))
            (g₁₂ := F.map f), ← vcomp_assoc (F.mapUnitIso a).inv (vcomp (F.mapCell C₁.unit) _ _ _)
            _ (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := F.map f), ← vcomp_assoc (F.mapUnitIso a).inv
            (F.mapCell C₁.unit) _ (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := F.map f)]
      -- 3. Normalize boundary casts.
    _ = _ := by
        rw [Cell.eq_cast_iff_heq]
        exact PseudoDoubleCategory.vcomp_heq_vcomp (D := E) _ _ _ _ _ _

/-- The composition comparison `F.mapComp` of a normal oplax double functor is invertible on any
pair of companions. -/
instance isIsoCell_mapComp_of_companion (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g) :
    IsIsoCell (F.mapComp C₁.loose C₂.loose) := by
  rw [← mapCompanion_comp_uniqueUpToIso_hom F C₁ C₂]
  exact CellIso.isIsoCell _

@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (OplaxDoubleFunctor.id D).mapCompanion C = C := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion]
  simp only [id_mapUnit]
  exact PseudoDoubleCategory.vcomp_id _

@[simp]
theorem comp_mapCompanion (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion]
  rw [comp_mapUnit]
  dsimp only [OplaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, G.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_cast_left]
  exact (PseudoDoubleCategory.vcomp_assoc (G.mapCell (F.mapCell C.counit))
    (G.mapCell (F.mapUnit b)) (G.mapUnit (F.obj b))
    (f₁₂ := G.map (F.map f)) (g₁₂ := G.map (𝟙 (F.obj b)))
    (by rw [← G.map_comp, Category.comp_id])
    (by rw [← G.map_comp, Category.comp_id, F.map_id]) _ _ _ _ _ _).symm

end Companion

section Conjoint

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapConjoint_unit_vcomp_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp
      (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
      (vcomp (F.mapCell C.counit) (F.mapUnit b)
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  calc
    vcomp
        (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
        (vcomp (F.mapCell C.counit) (F.mapUnit b)
          ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
        (Category.comp_id _) (Category.id_comp _)
      = vcomp (F.mapUnitIso a).inv
          (vcomp (vcomp (F.mapCell C.unit) (F.mapCell C.counit)
              (by rw [F.map_id, Category.comp_id]) (by rw [F.map_id, Category.id_comp]))
            (F.mapUnit b) (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
        rw [vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit) _ (f₂₃ := F.map f) (g₂₃ := F.map f),
          ← vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnit b)
            (f₁₂ := F.map f) (g₁₂ := F.map f)]
    _ = vcomp (F.mapUnitIso a).inv
          (vcomp (F.mapCell (unitCell f)) (F.mapUnit b) (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
        rw [← F.mapCell_vcomp C.unit C.counit (Category.comp_id f) (Category.id_comp f),
          C.unit_vcomp_counit]
    _ = vcomp (vcomp (F.mapUnitIso a).inv (F.mapUnit a) (Category.id_comp _) (Category.id_comp _))
          (unitCell (F.map f)) (Category.id_comp _) (Category.id_comp _) := by
        rw [F.mapUnit_naturality f,
          ← vcomp_assoc (F.mapUnitIso a).inv (F.mapUnit a) (unitCell (F.map f))
            (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj a))]
    _ = unitCell (F.map f) := by
        rw [← F.mapUnitIso_hom a, (F.mapUnitIso a).inv_hom_id, id_vcomp]

private theorem mapConjoint_hcomp_counit_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (vcomp (rightUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapCell C.counit) (F.mapUnit b)
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
          (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  -- 1. Factor `hcomp` of pasted counit/unit into whiskered `mapUnit` / `mapUnitIso` cells.
  rw [hcomp_vcomp_globular_right_left (F.mapCell C.counit) (F.mapUnit b) (F.mapUnitIso a).inv
      (F.mapCell C.unit) ((Category.comp_id _).trans (F.map_id b))
      ((Category.id_comp _).trans (F.map_id a))]
  calc
    vcomp (vcomp (rightUnitorInv (F.mapLoose C.loose)) (vcomp (vcomp
        (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnitIso a).inv) (hcomp (F.mapCell C.counit)
          (F.mapCell C.unit)) _ _) (Globular.whiskerRight (F.mapUnit b) (F.mapLoose C.loose)) _ _)
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _)
      -- 2. Reassociate right unitor against mapUnitIso.inv and pull F.mapComp past hcomp.
      = vcomp (F.mapGlobular (rightUnitorInv C.loose)) (vcomp (F.mapCell (hcomp C.counit C.unit))
          (F.mapGlobular (leftUnitor C.loose)) ((Category.comp_id _).trans (F.map_id b))
          ((Category.comp_id _).trans (F.map_id a))) (Category.id_comp _) (Category.id_comp _) := by
        rw [vcomp_assoc (rightUnitorInv _) _ (leftUnitor _) (f₂₃ := 𝟙 (F.obj b))
            (g₂₃ := 𝟙 (F.obj a)),
          vcomp_assoc _ (Globular.whiskerRight (F.mapUnit b) (F.mapLoose C.loose))
            (leftUnitor _) (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := 𝟙 (F.obj a)),
          vcomp_assoc (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnitIso a).inv)
            (hcomp (F.mapCell C.counit) (F.mapCell C.unit)) _ (f₂₃ := 𝟙 (F.obj b))
            (g₂₃ := 𝟙 (F.obj a)),
          ← vcomp_assoc (rightUnitorInv _) (Globular.whiskerLeft _ _) _ (f₁₂ := 𝟙 (F.obj b))
            (g₁₂ := 𝟙 (F.obj a)),
          vcomp_eq_of_globular _ _ _ _ (F.rightUnitorInv_comp_whiskerLeft_mapUnitIso_inv C.loose),
          vcomp_assoc (F.mapGlobular (rightUnitorInv C.loose)) (F.mapComp C.loose (looseId a)) _
            (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := 𝟙 (F.obj a)),
          ← vcomp_assoc (F.mapComp C.loose (looseId a)) (hcomp (F.mapCell C.counit)
            (F.mapCell C.unit)) _ (f₁₂ := F.map (𝟙 b)) (g₁₂ := F.map (𝟙 a)),
          ← F.mapComp_naturality C.counit C.unit, vcomp_assoc (F.mapCell (hcomp C.counit C.unit))
            (F.mapComp (looseId b) C.loose) _ (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := 𝟙 (F.obj a)),
          ← vcomp_assoc (F.mapComp (looseId b) C.loose) (Globular.whiskerRight (F.mapUnit b)
            (F.mapLoose C.loose)) (leftUnitor (F.mapLoose C.loose)) (f₁₂ := 𝟙 (F.obj b))
            (g₁₂ := 𝟙 (F.obj a)),
          vcomp_globular_right_eq _ _ _ _ (F.mapUnit_left C.loose), vcomp_cast_right]
      -- 3. Collapse via the conjoint triangle identity.
    _ = cellId (F.mapLoose C.loose) := by
        rw [← vcomp_assoc (F.mapGlobular (rightUnitorInv C.loose)) (F.mapCell _) (F.mapGlobular _)
            (f₁₂ := F.map (𝟙 b)) (g₁₂ := F.map (𝟙 a)),
          F.mapGlobular_vcomp, F.mapGlobular_def, vcomp_cast_right,
          ← F.cast_mapCell_vcomp _ _ (Category.comp_id _) (Category.comp_id _) (F.map_id _)
            (F.map_id _), C.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor,
          F.mapCell_id, Cell.cast_cast, Cell.cast_rfl]

/-- A normal oplax double functor preserves conjoints of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.mapConjoint C).loose`.
@[expose] noncomputable def mapConjoint (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnit b)
    ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
  unit := vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F C
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_hcomp_counit_unit F C

@[simp]
theorem mapConjoint_loose (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).loose = F.mapLoose C.loose :=
  rfl

@[simp]
theorem mapConjoint_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).unit =
      vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) :=
  (rfl)

@[simp]
theorem mapConjoint_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnit b)
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) :=
  (rfl)

@[simp]
theorem mapConjoint_cast (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Conjoint f) (h : f = g) :
    F.mapConjoint (C.cast h) = (F.mapConjoint C).cast (congrArg F.map h) := by
  subst h
  simp

/-- Preserving conjoints sends canonical comparisons to canonical comparisons. -/
@[simp]
theorem mapGlobular_conjoint_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Conjoint f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapConjoint C₁).uniqueUpToIso (F.mapConjoint C₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint C₁) (F.mapConjoint C₂) _ ?_
  dsimp only [mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom) (f₂₃ := F.map f) (g₂₃ := F.map (𝟙 a)),
    PrelaxDoubleFunctor.vcomp_mapGlobular, Conjoint.unit_vcomp_uniqueUpToIso_hom]

/-- The canonical comparison between `F.mapConjoint (Conjoint.id a)` and `Conjoint.id (F.obj a)`
is `F.mapUnit a`. -/
@[simp]
theorem mapConjoint_id_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    ((F.mapConjoint (Conjoint.id a)).uniqueUpToIso
        ((Conjoint.id (F.obj a)).cast (F.map_id a).symm)).hom =
      F.mapUnit a := by
  refine (Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint (Conjoint.id a))
    ((Conjoint.id (F.obj a)).cast (F.map_id a).symm) (F.mapUnit a) ?_).symm
  dsimp only [mapConjoint, Conjoint.id, Conjoint.cast]
  rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (cellId (F.mapLoose (looseId a)))
      (F.mapUnit a) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj a)),
    PseudoDoubleCategory.id_vcomp, ← F.mapUnitIso_hom a, Cell.eq_cast_iff_heq]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _
    (Category.comp_id _) (Category.comp_id _)).trans (heq_of_eq (F.mapUnitIso a).inv_hom_id)

private theorem mapConjoint_comp_interchange (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g)
    {f'' : F.obj b ⟶ F.obj c} {g'' : F.obj a ⟶ F.obj a}
    (hf : 𝟙 (F.obj b) ≫ F.map g = f'') (hg : 𝟙 (F.obj a) ≫ F.map (𝟙 a) = g'') :
    vcomp
      (hcomp (F.mapUnitIso b).inv (cellId (F.mapLoose C₁.loose)))
      (hcomp (F.mapCell C₂.unit)
        ((cellId (F.mapLoose C₁.loose)).cast (F.map_id b).symm (F.map_id a).symm)) hf hg =
    (hcomp
      (vcomp (F.mapUnitIso b).inv (F.mapCell C₂.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id b)))
      (cellId (F.mapLoose C₁.loose))).cast
      (by rw [← hf, Category.id_comp]) (by rw [← hg, Category.id_comp, F.map_id]) := by
  obtain rfl : f'' = F.map g := by rw [← hf, Category.id_comp]
  obtain rfl : g'' = 𝟙 (F.obj a) := by rw [← hg, Category.id_comp, F.map_id]
  simp only [Cell.cast_rfl]
  have h2 :
      vcomp (cellId (F.mapLoose C₁.loose))
        ((cellId (F.mapLoose C₁.loose)).cast (F.map_id b).symm (F.map_id a).symm)
        ((Category.id_comp _).trans (F.map_id b)) ((Category.id_comp _).trans (F.map_id a)) =
      cellId (F.mapLoose C₁.loose) := by
    rw [PseudoDoubleCategory.vcomp_cast_right, PseudoDoubleCategory.id_vcomp]
  calc
    vcomp
        (hcomp (F.mapUnitIso b).inv (cellId (F.mapLoose C₁.loose)))
        (hcomp (F.mapCell C₂.unit)
          ((cellId (F.mapLoose C₁.loose)).cast (F.map_id b).symm (F.map_id a).symm))
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
      = hcomp
          (vcomp (F.mapUnitIso b).inv (F.mapCell C₂.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id b)))
          (vcomp (cellId (F.mapLoose C₁.loose))
            ((cellId (F.mapLoose C₁.loose)).cast (F.map_id b).symm (F.map_id a).symm)
            ((Category.id_comp _).trans (F.map_id b))
            ((Category.id_comp _).trans (F.map_id a))) := by
          rw [PseudoDoubleCategory.interchange]
    _ = _ := by rw [h2]

/-- Under a normal oplax double functor, the composition comparison `F.mapComp` on two conjoints
is the canonical comparison isomorphism between `F.mapConjoint (C₁.comp C₂)` and
`(F.mapConjoint C₁).comp (F.mapConjoint C₂)`. -/
theorem mapConjoint_comp_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g) :
    ((F.mapConjoint (C₁.comp C₂)).uniqueUpToIso
        (((F.mapConjoint C₁).comp (F.mapConjoint C₂)).cast (F.map_comp f g).symm)).hom =
      F.mapComp C₂.loose C₁.loose := by
  refine (Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint (C₁.comp C₂))
    (((F.mapConjoint C₁).comp (F.mapConjoint C₂)).cast (F.map_comp f g).symm)
    (F.mapComp C₂.loose C₁.loose) ?_).symm
  dsimp only [mapConjoint, Conjoint.comp, Conjoint.cast]
  calc
    vcomp (vcomp (F.mapUnitIso a).inv (F.mapCell (vcomp (vcomp C₁.unit (leftUnitorInv C₁.loose)
            (Category.comp_id _) (Category.comp_id _)) (hcomp C₂.unit (cellId C₁.loose)) rfl
          (Category.id_comp _))) (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
        (F.mapComp C₂.loose C₁.loose) (Category.comp_id _) (Category.comp_id _)
      -- 1. Expand `F.mapCell_vcomp` and pull `F.mapComp` past `hcomp`.
      = vcomp (F.mapUnitIso a).inv (vcomp (F.mapCell C₁.unit) (vcomp (vcomp (F.mapGlobular
            (leftUnitorInv C₁.loose)) (F.mapComp (looseId b) C₁.loose) ((Category.id_comp _).trans
              (F.map_id b).symm) ((Category.id_comp _).trans (F.map_id a).symm))
          (hcomp (F.mapCell C₂.unit) (F.mapCell (cellId C₁.loose))) (by rw [F.map_id,
            Category.id_comp] : F.map (𝟙 b) ≫ F.map g = _) (by rw [← F.map_comp,
            Category.comp_id])) (F.map_comp f g).symm (by rw [← F.map_comp, Category.comp_id]))
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) := by
        rw [vcomp_assoc (F.mapUnitIso a).inv _ (F.mapComp C₂.loose C₁.loose) (f₂₃ := F.map (f ≫ g))
            (g₂₃ := F.map (𝟙 a)), F.mapCell_vcomp, F.mapCell_vcomp,
          vcomp_assoc (F.mapCell C₁.unit) (f₂₃ := F.map g) (g₂₃ := F.map (𝟙 a)),
          vcomp_assoc (F.mapCell C₁.unit) (f₂₃ := F.map g) (g₂₃ := F.map (𝟙 a)),
          vcomp_assoc (F.mapCell (leftUnitorInv C₁.loose)) (f₂₃ := F.map g) (g₂₃ := F.map (𝟙 a)),
          F.mapComp_naturality C₂.unit (cellId C₁.loose), ← vcomp_assoc (F.mapCell
            (leftUnitorInv C₁.loose)) (F.mapComp _ _) _ (f₁₂ := F.map (𝟙 b)) (g₁₂ := F.map (𝟙 a)),
          F.mapCell_globular (leftUnitorInv C₁.loose), vcomp_cast_left]
      -- 2. Apply left-unit coherence and interchange `(F.mapUnitIso b).inv` into `C₂.unit`.
    _ = vcomp (vcomp (vcomp (F.mapUnitIso a).inv (F.mapCell C₁.unit) (Category.id_comp _)
            ((Category.id_comp _).trans (F.map_id a))) (leftUnitorInv (F.mapLoose C₁.loose))
          (Category.comp_id _) (Category.comp_id _)) (hcomp (vcomp (F.mapUnitIso b).inv
          (F.mapCell C₂.unit) (Category.id_comp _) ((Category.id_comp _).trans (F.map_id b)))
          (cellId (F.mapLoose C₁.loose))) (F.map_comp f g).symm (Category.id_comp _) := by
        rw [vcomp_eq_of_globular _ _ _ _ (F.leftUnitorInv_comp_whiskerRight_mapUnitIso_inv
            C₁.loose).symm, vcomp_assoc (leftUnitorInv (F.mapLoose C₁.loose))
            (Globular.whiskerRight (F.mapUnitIso b).inv (F.mapLoose C₁.loose)) _
            (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj a)), F.mapCell_id, Globular.whiskerRight_def,
          mapConjoint_comp_interchange F C₁ C₂, vcomp_cast_right, ← vcomp_assoc
            (F.mapCell C₁.unit) (leftUnitorInv (F.mapLoose C₁.loose)) _ (f₁₂ := F.map f)
            (g₁₂ := F.map (𝟙 a)), ← vcomp_assoc (F.mapUnitIso a).inv (vcomp (F.mapCell C₁.unit) _ _
              _) _ (f₁₂ := F.map f) (g₁₂ := 𝟙 (F.obj a)), ← vcomp_assoc (F.mapUnitIso a).inv
            (F.mapCell C₁.unit) _ (f₁₂ := F.map f) (g₁₂ := 𝟙 (F.obj a))]
      -- 3. Normalize boundary casts.
    _ = _ := by
        rw [Cell.eq_cast_iff_heq]
        exact PseudoDoubleCategory.vcomp_heq_vcomp (D := E) _ _ _ _ _ _

/-- The composition comparison `F.mapComp` of a normal oplax double functor is invertible on any
pair of conjoints. -/
instance isIsoCell_mapComp_of_conjoint (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g) :
    IsIsoCell (F.mapComp C₂.loose C₁.loose) := by
  rw [← mapConjoint_comp_uniqueUpToIso_hom F C₁ C₂]
  exact CellIso.isIsoCell _

@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (OplaxDoubleFunctor.id D).mapConjoint C = C := by
  refine Conjoint.ext_of_counit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint]
  simp only [id_mapUnit]
  exact PseudoDoubleCategory.vcomp_id _

@[simp]
theorem comp_mapConjoint (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_counit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint]
  rw [comp_mapUnit]
  dsimp only [OplaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, G.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_cast_left]
  exact (PseudoDoubleCategory.vcomp_assoc (G.mapCell (F.mapCell C.counit))
    (G.mapCell (F.mapUnit b)) (G.mapUnit (F.obj b))
    (f₁₂ := G.map (𝟙 (F.obj b))) (g₁₂ := G.map (F.map f))
    (by rw [← G.map_comp, Category.comp_id, F.map_id])
    (by rw [← G.map_comp, Category.comp_id]) _ _ _ _ _ _).symm

end Conjoint

end OplaxDoubleFunctor

end TauCeti
