/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax

/-!
# Preservation of companions and conjoints by normal lax double functors

A normal lax double functor `F : LaxDoubleFunctor D E` (`[F.IsNormal]`) carries a companion
`C : Companion f` of a tight arrow `f : a ⟶ b` to a companion `F.mapCompanion C` of `F.map f`,
whose unit and counit are obtained by composing `F.mapCell C.unit` and `F.mapCell C.counit` with
`F.mapUnit a` and `(F.mapUnitIso b).inv`. Dually, `F` carries a conjoint `C : Conjoint f` to a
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
  calc
    vcomp
        (vcomp (F.mapUnit a) (F.mapCell C.unit)
          ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
        (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
          (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
        (Category.id_comp _) (Category.comp_id _)
      = vcomp (F.mapUnit a)
          (vcomp (vcomp (F.mapCell C.unit) (F.mapCell C.counit)
              (by rw [F.map_id, Category.id_comp]) (by rw [F.map_id, Category.comp_id]))
            (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
        rw [vcomp_assoc (F.mapUnit a) (F.mapCell C.unit) _ (f₂₃ := F.map f) (g₂₃ := F.map f),
          ← vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnitIso b).inv
            (f₁₂ := F.map f) (g₁₂ := F.map f)]
    _ = vcomp (vcomp (F.mapUnit a) (F.mapCell (unitCell f))
            (Category.id_comp _) (Category.id_comp _))
          (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _) := by
        rw [← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f),
          C.unit_vcomp_counit,
          ← vcomp_assoc (F.mapUnit a) (F.mapCell (unitCell f)) (F.mapUnitIso b).inv
            (f₁₂ := F.map f) (g₁₂ := F.map f)]
    _ = vcomp (vcomp (unitCell (F.map f)) (F.mapUnit b)
            (Category.comp_id _) (Category.comp_id _))
          (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _) := by
        rw [← F.mapUnit_naturality f]
    _ = unitCell (F.map f) := by
        rw [vcomp_vcomp_globular, ← F.mapUnitIso_hom b, (F.mapUnitIso b).hom_inv_id, vcomp_id]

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
  -- 1. Factor `hcomp` of pasted unit/counit into whiskered `mapUnit` / `mapUnitIso` cells.
  rw [hcomp_vcomp_globular_left_right (F.mapUnit a) (F.mapCell C.unit) (F.mapCell C.counit)
      (F.mapUnitIso b).inv ((Category.id_comp _).trans (F.map_id a))
      ((Category.comp_id _).trans (F.map_id b))]
  calc
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose)) (vcomp (vcomp (Globular.whiskerRight
      (F.mapUnit a) (F.mapLoose C.loose)) (hcomp (F.mapCell C.unit) (F.mapCell C.counit)) _ _)
      (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnitIso b).inv) _ _) (Category.id_comp _)
      (Category.id_comp _)) (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _)
      (Category.id_comp _)
      -- 2. Reassociate rightUnitor against mapUnitIso.inv and apply right-unit coherence.
      = vcomp (leftUnitorInv (F.mapLoose C.loose)) (vcomp (Globular.whiskerRight (F.mapUnit a)
          (F.mapLoose C.loose)) (vcomp (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
          (vcomp (F.mapComp C.loose (looseId b)) (F.mapGlobular (rightUnitor C.loose))
          (Category.id_comp _) (Category.id_comp _)) ((Category.comp_id _).trans (F.map_id a))
          ((Category.comp_id _).trans (F.map_id b))) (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
        rw [vcomp_assoc (leftUnitorInv _) _ (rightUnitor _) (f₂₃ := 𝟙 (F.obj a))
          (g₂₃ := 𝟙 (F.obj b)), vcomp_assoc _ (Globular.whiskerLeft (F.mapLoose C.loose)
          (F.mapUnitIso b).inv) (rightUnitor _) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj b)),
          vcomp_assoc (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
          (hcomp (F.mapCell C.unit) (F.mapCell C.counit)) _ (f₂₃ := 𝟙 (F.obj a))
          (g₂₃ := 𝟙 (F.obj b)), vcomp_eq_of_globular _ _ _ _
          (F.whiskerLeft_mapUnitIso_inv_comp_rightUnitor C.loose)]
      -- 3. Pull F.mapComp across hcomp by naturality and collapse left-unit coherence.
    _ = vcomp (F.mapGlobular (leftUnitorInv C.loose)) (vcomp (F.mapCell (hcomp C.unit C.counit))
          (F.mapGlobular (rightUnitor C.loose)) (Category.comp_id _) (Category.comp_id _))
          ((Category.id_comp _).trans (F.map_id a)) ((Category.id_comp _).trans (F.map_id b))
          := by
        rw [← vcomp_assoc (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
          (F.mapComp C.loose (looseId b)) (F.mapGlobular (rightUnitor C.loose))
          (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b)), F.mapComp_naturality C.unit C.counit,
          vcomp_assoc (F.mapComp (looseId a) C.loose) (F.mapCell (hcomp C.unit C.counit))
          (F.mapGlobular (rightUnitor C.loose)) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map (𝟙 b)),
          ← vcomp_assoc (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
          (F.mapComp (looseId a) C.loose) _ (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj b)),
          ← vcomp_assoc (leftUnitorInv (F.mapLoose C.loose)) _ _ (f₁₂ := 𝟙 (F.obj a))
          (g₁₂ := 𝟙 (F.obj b)), vcomp_globular_left_eq _ _ _ _
          (by simpa [Globular.comp_def] using (F.mapGlobular_leftUnitorInv C.loose).symm),
          vcomp_cast_left]
      -- 4. Collapse via the companion triangle identity.
    _ = cellId (F.mapLoose C.loose) := by
        rw [F.mapGlobular_vcomp_vcomp_mapGlobular,
          C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor, F.mapGlobular_cellId]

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

private theorem mapCompanion_comp_interchange (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g)
    {f'' : F.obj a ⟶ F.obj b} {g'' : F.obj c ⟶ F.obj c}
    (hf : F.map f ≫ 𝟙 (F.obj b) = f'') (hg : F.map (𝟙 c) ≫ 𝟙 (F.obj c) = g'') :
    vcomp
      (hcomp (F.mapCell C₁.counit)
        ((cellId (F.mapLoose C₂.loose)).cast (F.map_id b).symm (F.map_id c).symm))
      (hcomp (F.mapUnitIso b).inv (cellId (F.mapLoose C₂.loose))) hf hg =
    (hcomp
      (vcomp (F.mapCell C₁.counit) (F.mapUnitIso b).inv
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
      (cellId (F.mapLoose C₂.loose))).cast
      (by rw [← hf, Category.comp_id]) (by rw [← hg, Category.comp_id, F.map_id]) := by
  obtain rfl : f'' = F.map f := by rw [← hf, Category.comp_id]
  obtain rfl : g'' = 𝟙 (F.obj c) := by rw [← hg, Category.comp_id, F.map_id]
  simp only [Cell.cast_rfl]
  have h2 :
      vcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id b).symm (F.map_id c).symm)
        (cellId (F.mapLoose C₂.loose))
        ((Category.comp_id _).trans (F.map_id b)) ((Category.comp_id _).trans (F.map_id c)) =
      cellId (F.mapLoose C₂.loose) := by
    rw [PseudoDoubleCategory.vcomp_cast_left, PseudoDoubleCategory.vcomp_id]
  calc
    vcomp
        (hcomp (F.mapCell C₁.counit)
          ((cellId (F.mapLoose C₂.loose)).cast (F.map_id b).symm (F.map_id c).symm))
        (hcomp (F.mapUnitIso b).inv (cellId (F.mapLoose C₂.loose)))
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id c))
      = hcomp
          (vcomp (F.mapCell C₁.counit) (F.mapUnitIso b).inv
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
          (vcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id b).symm (F.map_id c).symm)
            (cellId (F.mapLoose C₂.loose))
            ((Category.comp_id _).trans (F.map_id b))
            ((Category.comp_id _).trans (F.map_id c))) := by
          rw [PseudoDoubleCategory.interchange]
    _ = _ := by rw [h2]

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
  calc
    vcomp (F.mapComp C₁.loose C₂.loose) (vcomp (F.mapCell (vcomp (vcomp (hcomp C₁.counit
            (cellId C₂.loose)) (leftUnitor C₂.loose) (Category.comp_id _) (Category.comp_id _))
          C₂.counit rfl (Category.id_comp _))) (F.mapUnitIso c).inv
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id c)))
        (Category.id_comp _) (Category.id_comp _)
      -- 1. Expand `F.mapCell_vcomp` and pull `F.mapComp` past `hcomp`.
      = vcomp (vcomp (vcomp (hcomp (F.mapCell C₁.counit) (F.mapCell (cellId C₂.loose)))
            (vcomp (F.mapComp (looseId b) C₂.loose) (F.mapGlobular (leftUnitor C₂.loose))
              ((Category.id_comp _).trans (F.map_id b).symm)
              ((Category.id_comp _).trans (F.map_id c).symm))
            (by rw [F.map_id, Category.comp_id]) (by rw [← F.map_comp, Category.comp_id]))
          (F.mapCell C₂.counit) (F.map_comp f g).symm (by rw [← F.map_comp, Category.comp_id]))
          (F.mapUnitIso c).inv (Category.comp_id _) ((Category.comp_id _).trans (F.map_id c)) := by
        rw [← vcomp_assoc (F.mapComp C₁.loose C₂.loose) _ (F.mapUnitIso c).inv
          (f₁₂ := F.map (f ≫ g)) (g₁₂ := F.map (𝟙 c)), F.mapCell_vcomp, F.mapCell_vcomp,
          ← vcomp_assoc (F.mapComp C₁.loose C₂.loose) _ (F.mapCell C₂.counit) (f₁₂ := F.map f)
          (g₁₂ := F.map (𝟙 c)), ← vcomp_assoc (F.mapComp C₁.loose C₂.loose) _ (F.mapCell
          (leftUnitor C₂.loose)) (f₁₂ := F.map f) (g₁₂ := F.map (𝟙 c)), ← F.mapComp_naturality
          C₁.counit (cellId C₂.loose), vcomp_assoc _ (F.mapComp (looseId b) C₂.loose) (F.mapCell
          (leftUnitor C₂.loose)) (f₂₃ := F.map (𝟙 b)) (g₂₃ := F.map (𝟙 c)),
          F.mapCell_globular (leftUnitor C₂.loose), vcomp_cast_right]
      -- 2. Apply left-unit coherence and interchange `(F.mapUnitIso b).inv`.
    _ = vcomp (vcomp (hcomp (vcomp (F.mapCell C₁.counit) (F.mapUnitIso b).inv (Category.comp_id _)
          ((Category.comp_id _).trans (F.map_id b))) (cellId (F.mapLoose C₂.loose))) (leftUnitor
          (F.mapLoose C₂.loose)) (Category.comp_id _) ((Category.id_comp _).trans
          (F.map_id c).symm)) (vcomp (F.mapCell C₂.counit) (F.mapUnitIso c).inv
          (Category.comp_id _) ((Category.comp_id _).trans (F.map_id c))) (F.map_comp f g).symm
          ((Category.comp_id _).trans (F.map_id c)) := by
        rw [vcomp_eq_of_globular _ _ _ _ (F.whiskerRight_mapUnitIso_inv_comp_leftUnitor
          C₂.loose).symm, ← vcomp_assoc (hcomp (F.mapCell C₁.counit) (F.mapCell
          (cellId C₂.loose))) (Globular.whiskerRight (F.mapUnitIso b).inv
          (F.mapLoose C₂.loose)) (leftUnitor (F.mapLoose C₂.loose)) (f₁₂ := F.map f)
          (g₁₂ := 𝟙 (F.obj c)), F.mapCell_id, Globular.whiskerRight_def,
          mapCompanion_comp_interchange F C₁ C₂, vcomp_cast_left, vcomp_assoc _
          (F.mapCell C₂.counit) (F.mapUnitIso c).inv (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj c))]
      -- 3. Normalize boundary casts.
    _ = _ := by
        rw [Cell.eq_cast_iff_heq]
        exact vcomp_heq_of_heq (D := E) rfl rfl rfl rfl (F.map_id c) rfl rfl
          (vcomp_heq_vcomp _ _ _ _ _ _) HEq.rfl _ _ _ _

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
  dsimp only [mapCompanion, LaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id]
  simp

@[simp]
theorem comp_mapCompanion (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion]
  rw [comp_mapUnit]
  dsimp only [LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, G.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_cast_right]
  exact PseudoDoubleCategory.vcomp_assoc (G.mapUnit (F.obj a)) (G.mapCell (F.mapUnit a))
    (G.mapCell (F.mapCell C.unit)) _ _ (f₂₃ := G.map (𝟙 (F.obj a))) (g₂₃ := G.map (F.map f))
    (by rw [← G.map_comp, Category.id_comp, F.map_id])
    (by rw [← G.map_comp, Category.id_comp]) _ _ _ _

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
  calc
    vcomp
        (vcomp (F.mapUnit a) (F.mapCell C.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
        (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
          ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
        (Category.comp_id _) (Category.id_comp _)
      = vcomp (F.mapUnit a)
          (vcomp (vcomp (F.mapCell C.unit) (F.mapCell C.counit)
              (by rw [F.map_id, Category.comp_id]) (by rw [F.map_id, Category.id_comp]))
            (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
        rw [vcomp_assoc (F.mapUnit a) (F.mapCell C.unit) _ (f₂₃ := F.map f) (g₂₃ := F.map f),
          ← vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnitIso b).inv
            (f₁₂ := F.map f) (g₁₂ := F.map f)]
    _ = vcomp (vcomp (F.mapUnit a) (F.mapCell (unitCell f))
            (Category.id_comp _) (Category.id_comp _))
          (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _) := by
        rw [← F.mapCell_vcomp C.unit C.counit (Category.comp_id f) (Category.id_comp f),
          C.unit_vcomp_counit,
          ← vcomp_assoc (F.mapUnit a) (F.mapCell (unitCell f)) (F.mapUnitIso b).inv
            (f₁₂ := F.map f) (g₁₂ := F.map f)]
    _ = vcomp (vcomp (unitCell (F.map f)) (F.mapUnit b)
            (Category.comp_id _) (Category.comp_id _))
          (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _) := by
        rw [← F.mapUnit_naturality f]
    _ = unitCell (F.map f) := by
        rw [vcomp_vcomp_globular, ← F.mapUnitIso_hom b, (F.mapUnitIso b).hom_inv_id, vcomp_id]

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
  -- 1. Factor `hcomp` of pasted counit/unit into whiskered `mapUnitIso` / `mapUnit` cells.
  rw [hcomp_vcomp_globular_right_left (F.mapCell C.counit) (F.mapUnitIso b).inv (F.mapUnit a)
      (F.mapCell C.unit) ((Category.comp_id _).trans (F.map_id b))
      ((Category.id_comp _).trans (F.map_id a))]
  calc
    vcomp (vcomp (rightUnitorInv (F.mapLoose C.loose)) (vcomp (vcomp (Globular.whiskerLeft
      (F.mapLoose C.loose) (F.mapUnit a)) (hcomp (F.mapCell C.counit) (F.mapCell C.unit)) _ _)
      (Globular.whiskerRight (F.mapUnitIso b).inv (F.mapLoose C.loose)) _ _) (Category.id_comp _)
      (Category.id_comp _)) (leftUnitor (F.mapLoose C.loose)) (Category.id_comp _)
      (Category.id_comp _)
      -- 2. Reassociate leftUnitor against mapUnitIso.inv and apply left-unit coherence.
      = vcomp (rightUnitorInv (F.mapLoose C.loose)) (vcomp (Globular.whiskerLeft
          (F.mapLoose C.loose) (F.mapUnit a)) (vcomp (hcomp (F.mapCell C.counit) (F.mapCell C.unit))
          (vcomp (F.mapComp (looseId b) C.loose) (F.mapGlobular (leftUnitor C.loose))
          (Category.id_comp _) (Category.id_comp _)) ((Category.comp_id _).trans (F.map_id b))
          ((Category.comp_id _).trans (F.map_id a))) (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
        rw [vcomp_assoc (rightUnitorInv _) _ (leftUnitor _) (f₂₃ := 𝟙 (F.obj b))
          (g₂₃ := 𝟙 (F.obj a)), vcomp_assoc _ (Globular.whiskerRight (F.mapUnitIso b).inv
          (F.mapLoose C.loose)) (leftUnitor _) (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := 𝟙 (F.obj a)),
          vcomp_assoc (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit a))
          (hcomp (F.mapCell C.counit) (F.mapCell C.unit)) _ (f₂₃ := 𝟙 (F.obj b))
          (g₂₃ := 𝟙 (F.obj a)), vcomp_eq_of_globular _ _ _ _
          (F.whiskerRight_mapUnitIso_inv_comp_leftUnitor C.loose)]
      -- 3. Pull F.mapComp across hcomp by naturality and collapse right-unit coherence.
    _ = vcomp (F.mapGlobular (rightUnitorInv C.loose)) (vcomp (F.mapCell (hcomp C.counit C.unit))
          (F.mapGlobular (leftUnitor C.loose)) (Category.comp_id _) (Category.comp_id _))
          ((Category.id_comp _).trans (F.map_id b)) ((Category.id_comp _).trans (F.map_id a))
          := by
        rw [← vcomp_assoc (hcomp (F.mapCell C.counit) (F.mapCell C.unit))
          (F.mapComp (looseId b) C.loose) (F.mapGlobular (leftUnitor C.loose))
          (f₁₂ := F.map (𝟙 b)) (g₁₂ := F.map (𝟙 a)), F.mapComp_naturality C.counit C.unit,
          vcomp_assoc (F.mapComp C.loose (looseId a)) (F.mapCell (hcomp C.counit C.unit))
          (F.mapGlobular (leftUnitor C.loose)) (f₂₃ := F.map (𝟙 b)) (g₂₃ := F.map (𝟙 a)),
          ← vcomp_assoc (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit a))
          (F.mapComp C.loose (looseId a)) _ (f₁₂ := 𝟙 (F.obj b)) (g₁₂ := 𝟙 (F.obj a)),
          ← vcomp_assoc (rightUnitorInv (F.mapLoose C.loose)) _ _ (f₁₂ := 𝟙 (F.obj b))
          (g₁₂ := 𝟙 (F.obj a)), vcomp_globular_left_eq _ _ _ _
          (by simpa [Globular.comp_def] using (F.mapGlobular_rightUnitorInv C.loose).symm),
          vcomp_cast_left]
      -- 4. Collapse via the conjoint triangle identity.
    _ = cellId (F.mapLoose C.loose) := by
        rw [F.mapGlobular_vcomp_vcomp_mapGlobular,
          C.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor, F.mapGlobular_cellId]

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

private theorem mapConjoint_comp_interchange (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g)
    {f'' : F.obj c ⟶ F.obj c} {g'' : F.obj a ⟶ F.obj b}
    (hf : F.map (𝟙 c) ≫ 𝟙 (F.obj c) = f'') (hg : F.map f ≫ 𝟙 (F.obj b) = g'') :
    vcomp
      (hcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id c).symm (F.map_id b).symm)
        (F.mapCell C₁.counit))
      (hcomp (cellId (F.mapLoose C₂.loose)) (F.mapUnitIso b).inv) hf hg =
    (hcomp (cellId (F.mapLoose C₂.loose))
      (vcomp (F.mapCell C₁.counit) (F.mapUnitIso b).inv
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))).cast
      (by rw [← hf, Category.comp_id, F.map_id]) (by rw [← hg, Category.comp_id]) := by
  obtain rfl : f'' = 𝟙 (F.obj c) := by rw [← hf, Category.comp_id, F.map_id]
  obtain rfl : g'' = F.map f := by rw [← hg, Category.comp_id]
  simp only [Cell.cast_rfl]
  have h2 :
      vcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id c).symm (F.map_id b).symm)
        (cellId (F.mapLoose C₂.loose))
        ((Category.comp_id _).trans (F.map_id c)) ((Category.comp_id _).trans (F.map_id b)) =
      cellId (F.mapLoose C₂.loose) := by
    rw [PseudoDoubleCategory.vcomp_cast_left, PseudoDoubleCategory.vcomp_id]
  calc
    vcomp
        (hcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id c).symm (F.map_id b).symm)
          (F.mapCell C₁.counit))
        (hcomp (cellId (F.mapLoose C₂.loose)) (F.mapUnitIso b).inv)
        ((Category.comp_id _).trans (F.map_id c)) (Category.comp_id _)
      = hcomp
          (vcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id c).symm (F.map_id b).symm)
            (cellId (F.mapLoose C₂.loose))
            ((Category.comp_id _).trans (F.map_id c))
            ((Category.comp_id _).trans (F.map_id b)))
          (vcomp (F.mapCell C₁.counit) (F.mapUnitIso b).inv
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)) := by
          rw [PseudoDoubleCategory.interchange]
    _ = _ := by rw [h2]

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
  calc
    vcomp (F.mapComp C₂.loose C₁.loose) (vcomp (F.mapCell (vcomp (vcomp (hcomp (cellId C₂.loose)
            C₁.counit) (rightUnitor C₂.loose) (Category.comp_id _) (Category.comp_id _))
          C₂.counit (Category.id_comp _) rfl)) (F.mapUnitIso c).inv
        ((Category.comp_id _).trans (F.map_id c)) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _)
      -- 1. Expand `F.mapCell_vcomp` and pull `F.mapComp` past `hcomp`.
      = vcomp (vcomp (vcomp (hcomp (F.mapCell (cellId C₂.loose)) (F.mapCell C₁.counit))
            (vcomp (F.mapComp C₂.loose (looseId b)) (F.mapGlobular (rightUnitor C₂.loose))
              ((Category.id_comp _).trans (F.map_id c).symm)
              ((Category.id_comp _).trans (F.map_id b).symm))
            (by rw [← F.map_comp, Category.comp_id]) (by rw [F.map_id, Category.comp_id]))
          (F.mapCell C₂.counit) (by rw [← F.map_comp, Category.comp_id]) (F.map_comp f g).symm)
          (F.mapUnitIso c).inv ((Category.comp_id _).trans (F.map_id c)) (Category.comp_id _) := by
        rw [← vcomp_assoc (F.mapComp C₂.loose C₁.loose) _ (F.mapUnitIso c).inv
          (f₁₂ := F.map (𝟙 c)) (g₁₂ := F.map (f ≫ g)), F.mapCell_vcomp, F.mapCell_vcomp,
          ← vcomp_assoc (F.mapComp C₂.loose C₁.loose) _ (F.mapCell C₂.counit) (f₁₂ := F.map (𝟙 c))
          (g₁₂ := F.map f), ← vcomp_assoc (F.mapComp C₂.loose C₁.loose) _ (F.mapCell
          (rightUnitor C₂.loose)) (f₁₂ := F.map (𝟙 c)) (g₁₂ := F.map f), ← F.mapComp_naturality
          (cellId C₂.loose) C₁.counit, vcomp_assoc _ (F.mapComp C₂.loose (looseId b)) (F.mapCell
          (rightUnitor C₂.loose)) (f₂₃ := F.map (𝟙 c)) (g₂₃ := F.map (𝟙 b)),
          F.mapCell_globular (rightUnitor C₂.loose), vcomp_cast_right]
      -- 2. Apply right-unit coherence and interchange `(F.mapUnitIso b).inv` into `C₁.counit`.
    _ = vcomp (vcomp (hcomp (cellId (F.mapLoose C₂.loose)) (vcomp (F.mapCell C₁.counit)
          (F.mapUnitIso b).inv ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)))
          (rightUnitor (F.mapLoose C₂.loose)) ((Category.id_comp _).trans (F.map_id c).symm)
          (Category.comp_id _)) (vcomp (F.mapCell C₂.counit) (F.mapUnitIso c).inv
          ((Category.comp_id _).trans (F.map_id c)) (Category.comp_id _)) (Category.comp_id _
          |>.trans (F.map_id c)) (F.map_comp f g).symm := by
        rw [vcomp_eq_of_globular _ _ _ _ (F.whiskerLeft_mapUnitIso_inv_comp_rightUnitor
          C₂.loose).symm, ← vcomp_assoc (hcomp (F.mapCell (cellId C₂.loose)) (F.mapCell
          C₁.counit)) (Globular.whiskerLeft (F.mapLoose C₂.loose) (F.mapUnitIso b).inv)
          (rightUnitor (F.mapLoose C₂.loose)) (f₁₂ := 𝟙 (F.obj c)) (g₁₂ := F.map f), F.mapCell_id,
          Globular.whiskerLeft_def, mapConjoint_comp_interchange F C₁ C₂, vcomp_cast_left,
          vcomp_assoc _ (F.mapCell C₂.counit) (F.mapUnitIso c).inv (f₂₃ := 𝟙 (F.obj c))
          (g₂₃ := F.map g)]
      -- 3. Normalize boundary casts.
    _ = _ := by
        rw [Cell.eq_cast_iff_heq]
        exact vcomp_heq_of_heq (D := E) rfl rfl rfl (F.map_id c) rfl rfl rfl
          (vcomp_heq_vcomp _ _ _ _ _ _) HEq.rfl _ _ _ _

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
  dsimp only [LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, G.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_cast_right]
  exact PseudoDoubleCategory.vcomp_assoc (G.mapUnit (F.obj a)) (G.mapCell (F.mapUnit a))
    (G.mapCell (F.mapCell C.unit)) _ _ (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (𝟙 (F.obj a)))
    (by rw [← G.map_comp, Category.id_comp])
    (by rw [← G.map_comp, Category.id_comp, F.map_id]) _ _ _ _

end Conjoint

end LaxDoubleFunctor

end TauCeti
