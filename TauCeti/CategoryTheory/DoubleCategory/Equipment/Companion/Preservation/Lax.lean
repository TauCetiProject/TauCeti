/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax

/-!
# Preservation of companions and conjoints by normal lax double functors

A normal lax double functor `F : LaxDoubleFunctor D E` (`[F.IsNormal]`) carries a companion
`C : Companion f` of a tight arrow `f : a ⟶ b` to a companion `F.mapCompanion C` of `F.map f`,
whose unit and counit are obtained by composing `F.mapCell C.unit` and `F.mapCell C.counit` with
`F.mapUnit a` and `(F.mapUnitIso b).inv`. Dually, `F` carries a conjoint `C : Conjoint f` to a
conjoint `F.mapConjoint C` of `F.map f`. Moreover, `F.mapComp` on a pair of companions (or
conjoints) coincides with the canonical `uniqueUpToIso` comparison and is therefore invertible, and
`F.companionMap` and `F.conjointMap` coincide with the canonical comparisons into `F.mapCompanion`
and `F.mapConjoint` and are likewise invertible.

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

/-! ### Normal lax double functors -/

namespace LaxDoubleFunctor

section Companion

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapCompanion_unit_vcomp_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp
      (vcomp (F.mapUnit a) (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  rw [vcomp_assoc_right_globular_left,
    ← vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnitIso b).inv
      (f₁₂ := F.map f) (g₁₂ := F.map f),
    ← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f),
    C.unit_vcomp_counit, F.mapUnit_vcomp_mapCell_unitCell_vcomp_mapUnitIso_inv f]

private theorem mapCompanion_hcomp_unit_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapUnit a) (F.mapCell C.unit)
            ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  calc
    _ = vcomp (leftUnitorInv (F.mapLoose C.loose))
          (vcomp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
            (vcomp (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
              (vcomp (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnitIso b).inv)
                (rightUnitor (F.mapLoose C.loose))
                (Category.id_comp _) (Category.id_comp _))
              ((Category.comp_id _).trans (F.map_id a))
              ((Category.comp_id _).trans (F.map_id b)))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
      rw [hcomp_vcomp_globular_left_right (F.mapUnit a) (F.mapCell C.unit) (F.mapCell C.counit)
          (F.mapUnitIso b).inv ((Category.id_comp _).trans (F.map_id a))
          ((Category.comp_id _).trans (F.map_id b)),
        vcomp_vcomp_globular, vcomp_vcomp_globular, vcomp_assoc_right_globular_left]
    _ = vcomp (leftUnitorInv (F.mapLoose C.loose))
          (vcomp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
            (vcomp (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
              (vcomp (F.mapComp C.loose (looseId b)) (F.mapGlobular (rightUnitor C.loose))
                (Category.id_comp _) (Category.id_comp _))
              ((Category.comp_id _).trans (F.map_id a))
              ((Category.comp_id _).trans (F.map_id b)))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
      rw [vcomp_eq_of_globular _ _ _ _ (F.whiskerLeft_mapUnitIso_inv_comp_rightUnitor C.loose)]
    _ = vcomp (leftUnitorInv (F.mapLoose C.loose))
          (vcomp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
            (vcomp (F.mapComp (looseId a) C.loose)
              (vcomp (F.mapCell (hcomp C.unit C.counit)) (F.mapGlobular (rightUnitor C.loose))
                ((Category.comp_id _).trans (F.map_id a))
                ((Category.comp_id _).trans (F.map_id b)))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
      rw [vcomp_assoc_globular_middle (hcomp (F.mapCell C.unit) (F.mapCell C.counit)),
        F.mapComp_naturality C.unit C.counit, vcomp_assoc_right_globular_left]
    _ = F.mapGlobular (vcomp (vcomp (leftUnitorInv C.loose) (hcomp C.unit C.counit)
            (Category.id_comp _) (Category.id_comp _))
          (rightUnitor C.loose) (Category.comp_id _) (Category.comp_id _)) := by
      rw [vcomp_assoc_globular_left (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose)),
        vcomp_assoc_globular_left (leftUnitorInv (F.mapLoose C.loose)),
        vcomp_vcomp_globular_eq_cast _ _ _ _ (F.mapUnit_left_inv C.loose),
        vcomp_cast_left, F.mapGlobular_vcomp_mapCell_vcomp_mapGlobular]
    _ = cellId (F.mapLoose C.loose) := by
      rw [C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor, F.mapGlobular_cellId]

/-- A normal lax double functor preserves companions of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.mapCompanion C).loose`.
@[expose] noncomputable def mapCompanion (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
    (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
  unit := vcomp (F.mapUnit a) (F.mapCell C.unit)
    ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
  unit_vcomp_counit := by exact mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact mapCompanion_hcomp_unit_counit F C

@[simp]
theorem mapCompanion_loose (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose :=
  rfl

@[simp]
theorem mapCompanion_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (F.mapUnit a) (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) :=
  (rfl)

@[simp]
theorem mapCompanion_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) :=
  (rfl)

@[simp]
theorem mapCompanion_cast (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h
  simp

/-- Preserving companions sends canonical comparisons to canonical comparisons. -/
@[simp]
theorem mapGlobular_companion_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [vcomp_assoc_right_globular_right, PrelaxDoubleFunctor.vcomp_mapGlobular,
    Companion.unit_vcomp_uniqueUpToIso_hom]

/-- The canonical comparison between `F.mapCompanion (Companion.id a)` and `Companion.id (F.obj a)`
is `(F.mapUnitIso a).inv`. -/
@[simp]
theorem mapCompanion_id_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    ((F.mapCompanion (Companion.id a)).uniqueUpToIso
        ((Companion.id (F.obj a)).cast (F.map_id a).symm)).hom =
      (F.mapUnitIso a).inv := by
  refine (Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion (Companion.id a))
    ((Companion.id (F.obj a)).cast (F.map_id a).symm) (F.mapUnitIso a).inv ?_).symm
  dsimp only [mapCompanion, Companion.id, Companion.cast]
  rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right,
    vcomp_assoc_right_globular_right, PseudoDoubleCategory.id_vcomp,
    ← F.mapUnitIso_hom a, Cell.eq_cast_iff_heq]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _
    (Category.comp_id _) (Category.comp_id _)).trans (heq_of_eq (F.mapUnitIso a).hom_inv_id)

/-- Under a normal lax double functor, the composition comparison `F.mapComp` on two companions
is the canonical comparison isomorphism between `(F.mapCompanion C₁).comp (F.mapCompanion C₂)` and
`F.mapCompanion (C₁.comp C₂)`. -/
theorem mapCompanion_comp_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g) :
    ((((F.mapCompanion C₁).comp (F.mapCompanion C₂)).cast (F.map_comp f g).symm).uniqueUpToIso
        (F.mapCompanion (C₁.comp C₂))).hom =
      F.mapComp C₁.loose C₂.loose := by
  refine (Companion.eq_uniqueUpToIso_hom_of_counit
    (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).cast (F.map_comp f g).symm)
    (F.mapCompanion (C₁.comp C₂)) (F.mapComp C₁.loose C₂.loose) ?_).symm
  dsimp only [mapCompanion, Companion.comp, Companion.cast]
  -- Reassociate `F.mapComp` onto the `C₁.counit`/`leftUnitor` factor, absorb it there,
  -- then drop the `(F.map_comp f g).symm` frame cast from `Companion.cast`.
  calc
    _ = vcomp
          (vcomp (F.mapComp C₁.loose C₂.loose)
            (F.mapCell (vcomp (hcomp C₁.counit (cellId C₂.loose)) (leftUnitor C₂.loose)
              (Category.comp_id f) (Category.comp_id (𝟙 c))))
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (F.mapCell C₂.counit) (F.mapUnitIso c).inv
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id c)))
          (F.map_comp f g).symm ((Category.comp_id _).trans (F.map_id c)) := by
      rw [vcomp_assoc_globular_left, F.mapCell_vcomp, vcomp_assoc_globular_left,
        vcomp_assoc _ (F.mapCell C₂.counit) (F.mapUnitIso c).inv
          (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj c))]
    _ = _ := by
      rw [F.mapComp_vcomp_mapCell_hcomp_cellId_vcomp_leftUnitor C₁.counit,
        vcomp_cast_left, Cell.eq_cast_iff_heq]
      exact vcomp_heq_vcomp _ _ _ _ _ _

/-- The composition comparison `F.mapComp` of a normal lax double functor is invertible on any
pair of companions. -/
instance isIsoCell_mapComp_of_companion (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g) :
    IsIsoCell (F.mapComp C₁.loose C₂.loose) := by
  rw [← mapCompanion_comp_uniqueUpToIso_hom F C₁ C₂]
  exact CellIso.isIsoCell _

@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (LaxDoubleFunctor.id D).mapCompanion C = C := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion]
  simp only [id_mapUnit]
  exact PseudoDoubleCategory.id_vcomp _

@[simp]
theorem comp_mapCompanion (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion]
  rw [comp_mapUnit]
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def,
    G.mapCell_vcomp, PseudoDoubleCategory.vcomp_cast_right]
  exact PseudoDoubleCategory.vcomp_assoc (G.mapUnit (F.obj a)) (G.mapCell (F.mapUnit a))
    (G.mapCell (F.mapCell C.unit)) _ _ (f₂₃ := G.map (𝟙 (F.obj a))) (g₂₃ := G.map (F.map f))
    (by rw [← G.map_comp, Category.id_comp, F.map_id])
    (by rw [← G.map_comp, Category.id_comp]) _ _ _ _

/-- For a normal lax double functor, the canonical companion comparison `F.companionMap Cf Cf'`
equals the unique comparison isomorphism `(Cf'.uniqueUpToIso (F.mapCompanion Cf)).hom`. -/
theorem companionMap_eq_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a c : D} {f : a ⟶ c} (Cf : Companion f) (Cf' : Companion (F.map f)) :
    F.companionMap Cf Cf' = (Cf'.uniqueUpToIso (F.mapCompanion Cf)).hom :=
  Companion.eq_uniqueUpToIso_hom_of_unit Cf' (F.mapCompanion Cf) _
    (F.unit_vcomp_companionMap Cf Cf')

/-- The canonical companion comparison `F.companionMap Cf Cf'` of a normal lax double functor is
invertible. -/
instance isIsoCell_companionMap (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a c : D} {f : a ⟶ c} (Cf : Companion f) (Cf' : Companion (F.map f)) :
    IsIsoCell (F.companionMap Cf Cf') := by
  rw [F.companionMap_eq_uniqueUpToIso_hom Cf Cf']
  exact CellIso.isIsoCell _

end Companion

section Conjoint

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapConjoint_unit_vcomp_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp
      (vcomp (F.mapUnit a) (F.mapCell C.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
      (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  rw [vcomp_assoc_right_globular_left,
    ← vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnitIso b).inv
      (f₁₂ := F.map f) (g₁₂ := F.map f),
    ← F.mapCell_vcomp C.unit C.counit (Category.comp_id f) (Category.id_comp f),
    C.unit_vcomp_counit, F.mapUnit_vcomp_mapCell_unitCell_vcomp_mapUnitIso_inv f]

private theorem mapConjoint_hcomp_counit_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (vcomp (rightUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
          (vcomp (F.mapUnit a) (F.mapCell C.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  calc
    _ = vcomp (rightUnitorInv (F.mapLoose C.loose))
          (vcomp (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit a))
            (vcomp (hcomp (F.mapCell C.counit) (F.mapCell C.unit))
              (vcomp (Globular.whiskerRight (F.mapUnitIso b).inv (F.mapLoose C.loose))
                (leftUnitor (F.mapLoose C.loose))
                (Category.id_comp _) (Category.id_comp _))
              ((Category.comp_id _).trans (F.map_id b))
              ((Category.comp_id _).trans (F.map_id a)))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
      rw [hcomp_vcomp_globular_right_left (F.mapCell C.counit) (F.mapUnitIso b).inv (F.mapUnit a)
          (F.mapCell C.unit) ((Category.comp_id _).trans (F.map_id b))
          ((Category.id_comp _).trans (F.map_id a)),
        vcomp_vcomp_globular, vcomp_vcomp_globular, vcomp_assoc_right_globular_left]
    _ = vcomp (rightUnitorInv (F.mapLoose C.loose))
          (vcomp (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit a))
            (vcomp (hcomp (F.mapCell C.counit) (F.mapCell C.unit))
              (vcomp (F.mapComp (looseId b) C.loose) (F.mapGlobular (leftUnitor C.loose))
                (Category.id_comp _) (Category.id_comp _))
              ((Category.comp_id _).trans (F.map_id b))
              ((Category.comp_id _).trans (F.map_id a)))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
      rw [vcomp_eq_of_globular _ _ _ _ (F.whiskerRight_mapUnitIso_inv_comp_leftUnitor C.loose)]
    _ = vcomp (rightUnitorInv (F.mapLoose C.loose))
          (vcomp (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit a))
            (vcomp (F.mapComp C.loose (looseId a))
              (vcomp (F.mapCell (hcomp C.counit C.unit)) (F.mapGlobular (leftUnitor C.loose))
                ((Category.comp_id _).trans (F.map_id b))
                ((Category.comp_id _).trans (F.map_id a)))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
      rw [vcomp_assoc_globular_middle (hcomp (F.mapCell C.counit) (F.mapCell C.unit)),
        F.mapComp_naturality C.counit C.unit, vcomp_assoc_right_globular_left]
    _ = F.mapGlobular (vcomp (vcomp (rightUnitorInv C.loose) (hcomp C.counit C.unit)
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor C.loose) (Category.comp_id _) (Category.comp_id _)) := by
      rw [vcomp_assoc_globular_left (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit a)),
        vcomp_assoc_globular_left (rightUnitorInv (F.mapLoose C.loose)),
        vcomp_vcomp_globular_eq_cast _ _ _ _ (F.mapUnit_right_inv C.loose),
        vcomp_cast_left, F.mapGlobular_vcomp_mapCell_vcomp_mapGlobular]
    _ = cellId (F.mapLoose C.loose) := by
      rw [C.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor, F.mapGlobular_cellId]

/-- A normal lax double functor preserves conjoints of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.mapConjoint C).loose`.
@[expose] noncomputable def mapConjoint (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
    ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
  unit := vcomp (F.mapUnit a) (F.mapCell C.unit)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F C
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_hcomp_counit_unit F C

@[simp]
theorem mapConjoint_loose (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).loose = F.mapLoose C.loose :=
  rfl

@[simp]
theorem mapConjoint_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).unit =
      vcomp (F.mapUnit a) (F.mapCell C.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) :=
  (rfl)

@[simp]
theorem mapConjoint_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) :=
  (rfl)

@[simp]
theorem mapConjoint_cast (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Conjoint f) (h : f = g) :
    F.mapConjoint (C.cast h) = (F.mapConjoint C).cast (congrArg F.map h) := by
  subst h
  simp

/-- Preserving conjoints sends canonical comparisons to canonical comparisons. -/
@[simp]
theorem mapGlobular_conjoint_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Conjoint f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapConjoint C₁).uniqueUpToIso (F.mapConjoint C₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint C₁) (F.mapConjoint C₂) _ ?_
  dsimp only [mapConjoint]
  rw [vcomp_assoc_right_globular_right, PrelaxDoubleFunctor.vcomp_mapGlobular,
    Conjoint.unit_vcomp_uniqueUpToIso_hom]

/-- The canonical comparison between `F.mapConjoint (Conjoint.id a)` and `Conjoint.id (F.obj a)`
is `(F.mapUnitIso a).inv`. -/
@[simp]
theorem mapConjoint_id_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    ((F.mapConjoint (Conjoint.id a)).uniqueUpToIso
        ((Conjoint.id (F.obj a)).cast (F.map_id a).symm)).hom =
      (F.mapUnitIso a).inv := by
  refine (Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint (Conjoint.id a))
    ((Conjoint.id (F.obj a)).cast (F.map_id a).symm) (F.mapUnitIso a).inv ?_).symm
  dsimp only [mapConjoint, Conjoint.id, Conjoint.cast]
  rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right,
    vcomp_assoc_right_globular_right, PseudoDoubleCategory.id_vcomp,
    ← F.mapUnitIso_hom a, Cell.eq_cast_iff_heq]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _
    (Category.comp_id _) (Category.comp_id _)).trans (heq_of_eq (F.mapUnitIso a).hom_inv_id)

/-- Under a normal lax double functor, the composition comparison `F.mapComp` on two conjoints
is the canonical comparison isomorphism between `(F.mapConjoint C₁).comp (F.mapConjoint C₂)` and
`F.mapConjoint (C₁.comp C₂)`. -/
theorem mapConjoint_comp_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g) :
    ((((F.mapConjoint C₁).comp (F.mapConjoint C₂)).cast (F.map_comp f g).symm).uniqueUpToIso
        (F.mapConjoint (C₁.comp C₂))).hom =
      F.mapComp C₂.loose C₁.loose := by
  refine (Conjoint.eq_uniqueUpToIso_hom_of_counit
    (((F.mapConjoint C₁).comp (F.mapConjoint C₂)).cast (F.map_comp f g).symm)
    (F.mapConjoint (C₁.comp C₂)) (F.mapComp C₂.loose C₁.loose) ?_).symm
  dsimp only [mapConjoint, Conjoint.comp, Conjoint.cast]
  -- Reassociate `F.mapComp` onto the `C₁.counit`/`rightUnitor` factor, absorb it there,
  -- then drop the `(F.map_comp f g).symm` frame cast from `Conjoint.cast`.
  calc
    _ = vcomp
          (vcomp (F.mapComp C₂.loose C₁.loose)
            (F.mapCell (vcomp (hcomp (cellId C₂.loose) C₁.counit) (rightUnitor C₂.loose)
              (Category.comp_id (𝟙 c)) (Category.comp_id f)))
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (F.mapCell C₂.counit) (F.mapUnitIso c).inv
            ((Category.comp_id _).trans (F.map_id c)) (Category.comp_id _))
          ((Category.comp_id _).trans (F.map_id c)) (F.map_comp f g).symm := by
      rw [vcomp_assoc_globular_left, F.mapCell_vcomp, vcomp_assoc_globular_left,
        vcomp_assoc _ (F.mapCell C₂.counit) (F.mapUnitIso c).inv
          (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := F.map g)]
    _ = _ := by
      rw [F.mapComp_vcomp_mapCell_hcomp_cellId_vcomp_rightUnitor C₁.counit,
        vcomp_cast_left, Cell.eq_cast_iff_heq]
      exact vcomp_heq_vcomp _ _ _ _ _ _

/-- The composition comparison `F.mapComp` of a normal lax double functor is invertible on any
pair of conjoints. -/
instance isIsoCell_mapComp_of_conjoint (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g) :
    IsIsoCell (F.mapComp C₂.loose C₁.loose) := by
  rw [← mapConjoint_comp_uniqueUpToIso_hom F C₁ C₂]
  exact CellIso.isIsoCell _

@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (LaxDoubleFunctor.id D).mapConjoint C = C := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint]
  simp only [id_mapUnit]
  exact PseudoDoubleCategory.id_vcomp _

@[simp]
theorem comp_mapConjoint (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint]
  rw [comp_mapUnit]
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def,
    G.mapCell_vcomp, PseudoDoubleCategory.vcomp_cast_right]
  exact PseudoDoubleCategory.vcomp_assoc (G.mapUnit (F.obj a)) (G.mapCell (F.mapUnit a))
    (G.mapCell (F.mapCell C.unit)) _ _ (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (𝟙 (F.obj a)))
    (by rw [← G.map_comp, Category.id_comp])
    (by rw [← G.map_comp, Category.id_comp, F.map_id]) _ _ _ _

/-- For a normal lax double functor, the canonical conjoint comparison `F.conjointMap Cg Cg'`
equals the unique comparison isomorphism `(Cg'.uniqueUpToIso (F.mapConjoint Cg)).hom`. -/
theorem conjointMap_eq_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {b d : D} {g : b ⟶ d} (Cg : Conjoint g) (Cg' : Conjoint (F.map g)) :
    F.conjointMap Cg Cg' = (Cg'.uniqueUpToIso (F.mapConjoint Cg)).hom :=
  Conjoint.eq_uniqueUpToIso_hom_of_unit Cg' (F.mapConjoint Cg) _
    (F.unit_vcomp_conjointMap Cg Cg')

/-- The canonical conjoint comparison `F.conjointMap Cg Cg'` of a normal lax double functor is
invertible. -/
instance isIsoCell_conjointMap (F : LaxDoubleFunctor D E) [F.IsNormal]
    {b d : D} {g : b ⟶ d} (Cg : Conjoint g) (Cg' : Conjoint (F.map g)) :
    IsIsoCell (F.conjointMap Cg Cg') := by
  rw [F.conjointMap_eq_uniqueUpToIso_hom Cg Cg']
  exact CellIso.isIsoCell _

end Conjoint

end LaxDoubleFunctor

end TauCeti
