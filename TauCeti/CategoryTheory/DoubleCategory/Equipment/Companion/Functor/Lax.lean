/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.CommSq
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax

/-!
# Preservation of companions and conjoints by normal lax double functors

Normal lax double functors preserve companions and conjoints of tight arrows: given a companion
`C` of `f : a ⟶ b` and a normal lax double functor `F`, the loose arrow `F.mapLoose C.loose`
carries a companion `F.mapCompanion C` of `F.map f` whose unit and counit are obtained by composing
`F.mapCell C.unit` and `F.mapCell C.counit` with `F.mapUnit a` and `(F.mapUnitIso b).inv`, and
dually for conjoints.

Preservation commutes with canonical comparisons `uniqueUpToIso`, `cellOfCommSq`, compositors,
tight frame casts, identities, and composition of normal lax double functors.

## Main declarations

* `TauCeti.LaxDoubleFunctor.mapCompanion` and `TauCeti.LaxDoubleFunctor.mapConjoint`: preservation
  of companions and conjoints by normal lax double functors, compatible with `uniqueUpToIso`
  (`mapGlobular_companionUniqueUpToIso_hom`, `mapGlobular_conjointUniqueUpToIso_hom`),
  `cellOfCommSq` (`mapCell_companionCellOfCommSq`, `mapCell_conjointCellOfCommSq`), compositor
  comparisons (`mapComp_companion_eq_uniqueUpToIso_hom`, `mapComp_conjoint_eq_uniqueUpToIso_hom`),
  tight frame casts, identity (`id_mapCompanion`, `id_mapConjoint`), and composition
  (`comp_mapCompanion`, `comp_mapConjoint`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6 (discussion following Example 6.4).
* M. Grandis and R. Paré, *Adjoints for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §1.2.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace LaxDoubleFunctor

section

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
  -- Reassociate, collapse `C.unit ≫ C.counit`, apply `mapUnit_naturality`, and cancel `mapUnitIso`.
  calc vcomp (vcomp (F.mapUnit a) (F.mapCell C.unit)
          ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
        (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
          (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
        (Category.id_comp _) (Category.comp_id _)
      = vcomp (F.mapUnit a)
          (vcomp (F.mapCell (vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f)))
            (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit)
              (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv _ _)
              (hf₁₂ := (Category.id_comp _).trans (F.map_id a)) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
              (hg₂₃ := Category.comp_id (F.map f))
              (hf := Category.id_comp _) (hg := Category.comp_id _)
              (hf' := Category.id_comp _) (hg' := Category.id_comp _),
            ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit)
              (F.mapUnitIso b).inv
              (hf₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
              (hg₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id f)))
              (hf₂₃ := Category.comp_id _) (hg₂₃ := (Category.comp_id _).trans (F.map_id b))
              (hf := Category.comp_id _) (hg := Category.comp_id _)
              (hf' := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
              (hg' := Category.comp_id _),
            ← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f)]
    _ = vcomp (vcomp (unitCell (F.map f)) (F.mapUnit b) (Category.comp_id _) (Category.comp_id _))
          (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _) := by
          rw [C.unit_vcomp_counit,
            ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell (unitCell f))
              (F.mapUnitIso b).inv (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _)
              (hf := Category.comp_id _) (hg := Category.comp_id _)
              (hf' := Category.id_comp _) (hg' := Category.id_comp _),
            ← F.mapUnit_naturality f]
    _ = unitCell (F.map f) := by
          rw [PseudoDoubleCategory.vcomp_assoc (unitCell (F.map f)) (F.mapUnit b)
              (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _)
              (Category.id_comp _) (Category.id_comp _),
            ← F.mapUnitIso_hom b, CellIso.hom_inv_id, PseudoDoubleCategory.vcomp_id]

private theorem mapCompanion_hcomp_unit_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp
      (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapUnit a) (F.mapCell C.unit)
            ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  set H : Globular (F.mapLoose (looseId a) ⊙ F.mapLoose C.loose)
      (F.mapLoose C.loose ⊙ F.mapLoose (looseId b)) :=
    (hcomp (F.mapCell C.unit) (F.mapCell C.counit)).cast (F.map_id a) (F.map_id b)
  have hcast :
      vcomp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
        (vcomp (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
          (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnitIso b).inv)
          (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) =
        Globular.comp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
          (Globular.comp H (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnitIso b).inv)) := by
    have hH : hcomp (F.mapCell C.unit) (F.mapCell C.counit) =
        H.cast (F.map_id a).symm (F.map_id b).symm := by simp [H]
    rw [hH, PseudoDoubleCategory.vcomp_cast_left,
      ← PseudoDoubleCategory.cast_vcomp _ _ (Category.id_comp _) (Category.id_comp _)
        (F.map_id a).symm rfl,
      PseudoDoubleCategory.vcomp_cast_right, ← Globular.comp_def, ← Globular.comp_def]
  have hnat :
      Globular.comp H (F.mapComp C.loose (looseId b)) =
        Globular.comp (F.mapComp (looseId a) C.loose) (F.mapGlobular (hcomp C.unit C.counit)) := by
    have h := congrArg (Cell.cast · (F.map_id a) (F.map_id b))
      (F.mapComp_naturality C.unit C.counit)
    rw [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.cast_vcomp,
      F.mapCell_globular (hcomp C.unit C.counit), PseudoDoubleCategory.vcomp_cast_right] at h
    simpa only [H, Globular.comp_def, PseudoDoubleCategory.vcomp_cast_left] using h
  -- Interchange into `Globular.comp`, absorb `rightUnitor` via `mapUnitIso_inv_right`, push
  -- `mapComp` left via `hnat`, absorb `leftUnitorInv` via `mapUnit_left_inv`, then collapse `C`.
  rw [PseudoDoubleCategory.hcomp_vcomp_vcomp_three, hcast,
    ← Globular.comp_def (leftUnitorInv (F.mapLoose C.loose)),
    ← Globular.comp_def (Globular.comp (leftUnitorInv (F.mapLoose C.loose)) _),
    Globular.comp_assoc, Globular.comp_assoc, Globular.comp_assoc,
    F.mapUnitIso_inv_right C.loose, ← Globular.comp_assoc H, hnat,
    Globular.comp_assoc (F.mapComp (looseId a) C.loose), ← F.mapGlobular_comp,
    ← Globular.comp_assoc (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose)),
    ← Globular.comp_assoc (leftUnitorInv (F.mapLoose C.loose)),
    F.mapUnit_left_inv C.loose, ← F.mapGlobular_comp, ← Globular.comp_assoc,
    Globular.comp_def, Globular.comp_def,
    C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor,
    PrelaxDoubleFunctor.mapGlobular_cellId]

/-- A normal lax double functor sends a companion of `f` to a companion of `F.map f`.
Exposed so `loose` computes to `F.mapLoose C.loose` in downstream signatures. -/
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

@[simp] theorem mapCompanion_loose (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := rfl

@[simp] theorem mapCompanion_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit = vcomp (F.mapUnit a) (F.mapCell C.unit)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) := rfl

@[simp] theorem mapCompanion_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit = vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
      (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) := rfl

@[simp] theorem mapCompanion_cast (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by subst h; simp

/-- Preserving companions commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapGlobular_companionUniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, C₁.unit_vcomp_uniqueUpToIso_hom]

/-- A normal lax double functor maps `Companion.cellOfCommSq` to the canonical cell between
preserved companions for the mapped commutative square. -/
theorem mapCell_companionCellOfCommSq (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    F.mapCell (Companion.cellOfCommSq C₁ C₂ sq) =
      Companion.cellOfCommSq (F.mapCompanion C₁) (F.mapCompanion C₂)
        (by rw [← F.map_comp, sq, F.map_comp]) := by
  refine Companion.eq_cellOfCommSq_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ _ ?_
  dsimp only [mapCompanion]
  calc vcomp (vcomp (F.mapUnit a₁) (F.mapCell C₁.unit)
          ((Category.id_comp _).trans (F.map_id a₁)) (Category.id_comp _))
        (F.mapCell (Companion.cellOfCommSq C₁ C₂ sq)) (Category.id_comp (F.map h))
        (by rw [← F.map_comp, sq, F.map_comp])
      = vcomp (F.mapUnit a₁) (F.mapCell (vcomp C₁.unit (Companion.cellOfCommSq C₁ C₂ sq)
          (Category.id_comp h) sq)) (Category.id_comp (F.map h))
          ((Category.id_comp _).trans (F.map_comp h f₂)) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a₁) (F.mapCell C₁.unit)
              (F.mapCell (Companion.cellOfCommSq C₁ C₂ sq))
              (hf₁₂ := (Category.id_comp _).trans (F.map_id a₁)) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp h)))
              (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map sq))
              (hf := Category.id_comp (F.map h)) (hg := by rw [← F.map_comp, sq, F.map_comp])
              (hf' := Category.id_comp (F.map h))
              (hg' := (Category.id_comp _).trans (F.map_comp h f₂)),
            ← F.mapCell_vcomp C₁.unit (Companion.cellOfCommSq C₁ C₂ sq)
              (Category.id_comp h) sq]
    _ = vcomp (unitCell (F.map h))
          (vcomp (F.mapUnit a₂) (F.mapCell C₂.unit)
            ((Category.id_comp _).trans (F.map_id a₂)) (Category.id_comp _))
          (Category.comp_id (F.map h)) rfl := by
          rw [Companion.unit_vcomp_cellOfCommSq,
            F.mapCell_vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl,
            ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a₁) (F.mapCell (unitCell h))
              (F.mapCell C₂.unit)
              (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id h)))
              (hg₂₃ := (F.map_comp _ _).symm)
              (hf := (congrArg (F.map h ≫ ·) (F.map_id a₂)).trans (Category.comp_id (F.map h)))
              (hg := rfl)
              (hf' := Category.id_comp (F.map h))
              (hg' := (Category.id_comp _).trans (F.map_comp h f₂)),
            ← F.mapUnit_naturality h,
            PseudoDoubleCategory.vcomp_assoc (unitCell (F.map h)) (F.mapUnit a₂)
              (F.mapCell C₂.unit) (Category.comp_id _) (Category.comp_id _)
              ((Category.id_comp _).trans (F.map_id a₂)) (Category.id_comp _)]

/-- The identity lax double functor preserves companions strictly. -/
@[simp] theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (LaxDoubleFunctor.id D).mapCompanion C = C := by
  refine Companion.ext_of_unit rfl ?_
  rw [mapCompanion_unit]
  dsimp only [LaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.id_vcomp C.unit)

/-- Preserving companions along a composite of normal lax double functors agrees with preserving
them in two steps. -/
theorem comp_mapCompanion (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  rw [mapCompanion_unit, mapCompanion_unit, mapCompanion_unit]
  exact F.comp_mapUnit_vcomp_mapCell G C.unit _ _ _ _

private theorem mapComp_hcomp_unit_companion (F : LaxDoubleFunctor D E)
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C : Companion f) (G : Companion g) :
    vcomp (hcomp (cellId (F.mapLoose C.loose))
        (vcomp (F.mapUnit b) (F.mapCell G.unit)
          ((Category.id_comp _).trans (F.map_id b)) (Category.id_comp _)))
        (F.mapComp C.loose G.loose) (Category.id_comp _) (Category.comp_id _) =
      vcomp (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))
        (vcomp (F.mapComp C.loose (looseId b)) (F.mapCell (hcomp (cellId C.loose) G.unit))
          ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  have hnat :
      vcomp (hcomp (cellId (F.mapLoose C.loose)) ((F.mapCell G.unit).cast (F.map_id b) rfl))
          (F.mapComp C.loose G.loose) (Category.id_comp _) (Category.comp_id _) =
        vcomp (F.mapComp C.loose (looseId b)) (F.mapCell (hcomp (cellId C.loose) G.unit))
          ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) := by
    have h := congrArg (Cell.cast · (F.map_id a) rfl)
      (F.mapComp_naturality (cellId C.loose) G.unit)
    rw [PseudoDoubleCategory.cast_vcomp, F.mapCell_id,
      show F.mapCell G.unit =
          ((F.mapCell G.unit).cast (F.map_id b) rfl).cast (F.map_id b).symm rfl from
        (Cell.cast_rfl _).symm.trans (Cell.cast_cast _ _ _ _ _).symm,
      PseudoDoubleCategory.hcomp_cast, PseudoDoubleCategory.vcomp_cast_left,
      PseudoDoubleCategory.cast_vcomp] at h
    exact h
  have hsplit :
      hcomp (cellId (F.mapLoose C.loose))
          (vcomp (F.mapUnit b) (F.mapCell G.unit)
            ((Category.id_comp _).trans (F.map_id b)) (Category.id_comp _)) =
        vcomp (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))
          (hcomp (cellId (F.mapLoose C.loose)) ((F.mapCell G.unit).cast (F.map_id b) rfl))
          (Category.id_comp _) (Category.id_comp _) := by
    rw [Globular.whiskerLeft_def]
    calc hcomp (cellId (F.mapLoose C.loose)) (vcomp (F.mapUnit b) (F.mapCell G.unit) _ _)
        = hcomp (vcomp (cellId (F.mapLoose C.loose)) (cellId (F.mapLoose C.loose))
              (Category.id_comp _) (Category.id_comp _))
            (vcomp (F.mapUnit b) ((F.mapCell G.unit).cast (F.map_id b) rfl)
              (Category.id_comp _) (Category.id_comp _)) := by
            rw [PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_cast_right]
      _ = _ := PseudoDoubleCategory.interchange _ _ _ _ _ _ _
  rw [hsplit, PseudoDoubleCategory.vcomp_assoc _ _ (F.mapComp C.loose G.loose)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.comp_id _),
    hnat,
    ← PseudoDoubleCategory.vcomp_assoc (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))
      (F.mapComp C.loose (looseId b)) (F.mapCell (hcomp (cellId C.loose) G.unit))
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := (Category.id_comp _).trans (F.map_id a)) (hg₂₃ := Category.id_comp _)]

/-- For companions `C : Companion f` and `G : Companion g`, the compositor
`F.mapComp C.loose G.loose` equals the forward cell of the canonical comparison isomorphism from
`(F.mapCompanion C).comp (F.mapCompanion G)` to
`(F.mapCompanion (C.comp G)).cast (F.map_comp f g)`. -/
theorem mapComp_companion_eq_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C : Companion f) (G : Companion g) :
    F.mapComp C.loose G.loose =
      (((F.mapCompanion C).comp (F.mapCompanion G)).uniqueUpToIso
        ((F.mapCompanion (C.comp G)).cast (F.map_comp f g))).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit ((F.mapCompanion C).comp (F.mapCompanion G))
    ((F.mapCompanion (C.comp G)).cast (F.map_comp f g)) (F.mapComp C.loose G.loose) ?_
  rw [Companion.cast_unit, mapCompanion_unit, Companion.comp_unit]
  dsimp only [mapCompanion, Companion.comp, Companion.cast]
  rw [PseudoDoubleCategory.vcomp_assoc _ _ (F.mapComp C.loose G.loose)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := rfl)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.comp_id _),
    mapComp_hcomp_unit_companion,
    PseudoDoubleCategory.vcomp_assoc (vcomp (F.mapUnit a) (F.mapCell C.unit) _ _)
      (rightUnitorInv (F.mapLoose C.loose)) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (F.mapLoose C.loose))
      (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b)) _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (rightUnitorInv (F.mapLoose C.loose))
        (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b)) _ _)
      (F.mapComp C.loose (looseId b)) (F.mapCell (hcomp (cellId C.loose) G.unit))
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := (Category.id_comp _).trans (F.map_id a)) (hg₂₃ := Category.id_comp _),
    ← Globular.comp_def, ← Globular.comp_def, Globular.comp_assoc, F.mapUnit_right_inv C.loose,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit)
      (vcomp (F.mapGlobular (rightUnitorInv C.loose))
        (F.mapCell (hcomp (cellId C.loose) G.unit)) _ _)
      (hf₁₂ := (Category.id_comp _).trans (F.map_id a)) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := rfl),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit)
      (F.mapGlobular (rightUnitorInv C.loose)) (F.mapCell (hcomp (cellId C.loose) G.unit))
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular,
    ← F.cast_mapCell_vcomp (vcomp C.unit (rightUnitorInv C.loose) _ _)
      (hcomp (cellId C.loose) G.unit) (Category.id_comp _) rfl rfl (F.map_comp f g),
    PseudoDoubleCategory.vcomp_cast_right, PseudoDoubleCategory.cast_vcomp]

private theorem mapConjoint_unit_vcomp_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    vcomp
      (vcomp (F.mapUnit a) (F.mapCell G.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
      (vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  -- Reassociate, collapse `G.unit ≫ G.counit`, apply `mapUnit_naturality`, and cancel `mapUnitIso`.
  calc vcomp (vcomp (F.mapUnit a) (F.mapCell G.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
        (vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv
          ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
        (Category.comp_id _) (Category.id_comp _)
      = vcomp (F.mapUnit a)
          (vcomp (F.mapCell (vcomp G.unit G.counit (Category.comp_id f) (Category.id_comp f)))
            (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell G.unit)
              (vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv _ _)
              (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a))
              (hf₂₃ := Category.comp_id _)
              (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
              (hf := Category.comp_id _) (hg := Category.id_comp _)
              (hf' := Category.id_comp _) (hg' := Category.id_comp _),
            ← PseudoDoubleCategory.vcomp_assoc (F.mapCell G.unit) (F.mapCell G.counit)
              (F.mapUnitIso b).inv
              (hf₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id f)))
              (hg₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
              (hf₂₃ := (Category.comp_id _).trans (F.map_id b)) (hg₂₃ := Category.comp_id _)
              (hf := Category.comp_id _) (hg := Category.comp_id _) (hf' := Category.comp_id _)
              (hg' := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f))),
            ← F.mapCell_vcomp G.unit G.counit (Category.comp_id f) (Category.id_comp f)]
    _ = vcomp (vcomp (unitCell (F.map f)) (F.mapUnit b) (Category.comp_id _) (Category.comp_id _))
          (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _) := by
          rw [G.unit_vcomp_counit,
            ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell (unitCell f))
              (F.mapUnitIso b).inv (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _)
              (hf := Category.comp_id _) (hg := Category.comp_id _)
              (hf' := Category.id_comp _) (hg' := Category.id_comp _),
            ← F.mapUnit_naturality f]
    _ = unitCell (F.map f) := by
          rw [PseudoDoubleCategory.vcomp_assoc (unitCell (F.map f)) (F.mapUnit b)
              (F.mapUnitIso b).inv (Category.comp_id _) (Category.comp_id _)
              (Category.id_comp _) (Category.id_comp _),
            ← F.mapUnitIso_hom b, CellIso.hom_inv_id, PseudoDoubleCategory.vcomp_id]

private theorem mapConjoint_counit_hcomp_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    vcomp
      (vcomp (rightUnitorInv (F.mapLoose G.loose))
        (hcomp
          (vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
          (vcomp (F.mapUnit a) (F.mapCell G.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose G.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose G.loose) := by
  set H : Globular (F.mapLoose G.loose ⊙ F.mapLoose (looseId a))
      (F.mapLoose (looseId b) ⊙ F.mapLoose G.loose) :=
    (hcomp (F.mapCell G.counit) (F.mapCell G.unit)).cast (F.map_id b) (F.map_id a)
  have hcast :
      vcomp (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a))
        (vcomp (hcomp (F.mapCell G.counit) (F.mapCell G.unit))
          (Globular.whiskerRight (F.mapUnitIso b).inv (F.mapLoose G.loose))
          ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) =
        Globular.comp (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a))
          (Globular.comp H (Globular.whiskerRight (F.mapUnitIso b).inv (F.mapLoose G.loose))) := by
    have hH : hcomp (F.mapCell G.counit) (F.mapCell G.unit) =
        H.cast (F.map_id b).symm (F.map_id a).symm := by simp [H]
    rw [hH, PseudoDoubleCategory.vcomp_cast_left,
      ← PseudoDoubleCategory.cast_vcomp _ _ (Category.id_comp _) (Category.id_comp _)
        rfl (F.map_id a).symm,
      PseudoDoubleCategory.vcomp_cast_right, ← Globular.comp_def, ← Globular.comp_def]
  have hnat :
      Globular.comp H (F.mapComp (looseId b) G.loose) =
        Globular.comp (F.mapComp G.loose (looseId a)) (F.mapGlobular (hcomp G.counit G.unit)) := by
    have h := congrArg (Cell.cast · (F.map_id b) (F.map_id a))
      (F.mapComp_naturality G.counit G.unit)
    rw [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.cast_vcomp,
      F.mapCell_globular (hcomp G.counit G.unit), PseudoDoubleCategory.vcomp_cast_right] at h
    simpa only [H, Globular.comp_def, PseudoDoubleCategory.vcomp_cast_left] using h
  -- Interchange into `Globular.comp`, absorb `leftUnitor` via `mapUnitIso_inv_left`, push
  -- `mapComp` left via `hnat`, absorb `rightUnitorInv` via `mapUnit_right_inv`, then collapse `G`.
  rw [PseudoDoubleCategory.hcomp_vcomp_vcomp_three_symm, hcast,
    ← Globular.comp_def (rightUnitorInv (F.mapLoose G.loose)),
    ← Globular.comp_def (Globular.comp (rightUnitorInv (F.mapLoose G.loose)) _),
    Globular.comp_assoc, Globular.comp_assoc, Globular.comp_assoc,
    F.mapUnitIso_inv_left G.loose, ← Globular.comp_assoc H, hnat,
    Globular.comp_assoc (F.mapComp G.loose (looseId a)), ← F.mapGlobular_comp,
    ← Globular.comp_assoc (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a)),
    ← Globular.comp_assoc (rightUnitorInv (F.mapLoose G.loose)),
    F.mapUnit_right_inv G.loose, ← F.mapGlobular_comp, ← Globular.comp_assoc,
    Globular.comp_def, Globular.comp_def,
    G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor,
    PrelaxDoubleFunctor.mapGlobular_cellId]

/-- A normal lax double functor sends a conjoint of `f` to a conjoint of `F.map f`.
Exposed so `loose` computes to `F.mapLoose G.loose` in downstream signatures. -/
@[expose] noncomputable def mapConjoint (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose G.loose
  counit := vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv
    ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
  unit := vcomp (F.mapUnit a) (F.mapCell G.unit)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F G
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_counit_hcomp_unit F G

@[simp] theorem mapConjoint_loose (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := rfl

@[simp] theorem mapConjoint_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).unit = vcomp (F.mapUnit a) (F.mapCell G.unit)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) := rfl

@[simp] theorem mapConjoint_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).counit = vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv
      ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) := rfl

@[simp] theorem mapConjoint_cast (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by subst h; simp

/-- Preserving conjoints commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapGlobular_conjointUniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ ?_
  dsimp only [mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell G₁.unit)
      (F.mapGlobular (G₁.uniqueUpToIso G₂).hom)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, G₁.unit_vcomp_uniqueUpToIso_hom]

/-- A normal lax double functor maps `Conjoint.cellOfCommSq` to the canonical cell between
preserved conjoints for the mapped commutative square. -/
theorem mapCell_conjointCellOfCommSq (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    F.mapCell (Conjoint.cellOfCommSq G₁ G₂ sq) =
      Conjoint.cellOfCommSq (F.mapConjoint G₁) (F.mapConjoint G₂)
        (by rw [← F.map_comp, sq, F.map_comp]) := by
  refine Conjoint.eq_cellOfCommSq_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ _ ?_
  dsimp only [mapConjoint]
  calc vcomp (vcomp (F.mapUnit a₁) (F.mapCell G₁.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₁)))
        (F.mapCell (Conjoint.cellOfCommSq G₁ G₂ sq))
        (by rw [← F.map_comp, sq, F.map_comp]) (Category.id_comp (F.map h))
      = vcomp (F.mapUnit a₁) (F.mapCell (vcomp G₁.unit (Conjoint.cellOfCommSq G₁ G₂ sq)
          sq (Category.id_comp h))) ((Category.id_comp _).trans (F.map_comp h f₂))
          (Category.id_comp (F.map h)) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a₁) (F.mapCell G₁.unit)
              (F.mapCell (Conjoint.cellOfCommSq G₁ G₂ sq))
              (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a₁))
              (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map sq))
              (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp h)))
              (hf := by rw [← F.map_comp, sq, F.map_comp]) (hg := Category.id_comp (F.map h))
              (hf' := (Category.id_comp _).trans (F.map_comp h f₂))
              (hg' := Category.id_comp (F.map h)),
            ← F.mapCell_vcomp G₁.unit (Conjoint.cellOfCommSq G₁ G₂ sq)
              sq (Category.id_comp h)]
    _ = vcomp (unitCell (F.map h))
          (vcomp (F.mapUnit a₂) (F.mapCell G₂.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₂)))
          rfl (Category.comp_id (F.map h)) := by
          rw [Conjoint.unit_vcomp_cellOfCommSq,
            F.mapCell_vcomp (unitCell h) G₂.unit rfl (Category.comp_id h),
            ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a₁) (F.mapCell (unitCell h))
              (F.mapCell G₂.unit)
              (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm)
              (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id h)))
              (hf := rfl)
              (hg := (congrArg (F.map h ≫ ·) (F.map_id a₂)).trans (Category.comp_id (F.map h)))
              (hf' := (Category.id_comp _).trans (F.map_comp h f₂))
              (hg' := Category.id_comp (F.map h)),
            ← F.mapUnit_naturality h,
            PseudoDoubleCategory.vcomp_assoc (unitCell (F.map h)) (F.mapUnit a₂)
              (F.mapCell G₂.unit) (Category.comp_id _) (Category.comp_id _)
              (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₂))]

/-- The identity lax double functor preserves conjoints strictly. -/
@[simp] theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (LaxDoubleFunctor.id D).mapConjoint G = G := by
  refine Conjoint.ext_of_unit rfl ?_
  rw [mapConjoint_unit]
  dsimp only [LaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.id_vcomp G.unit)

/-- Preserving conjoints along a composite of normal lax double functors agrees with preserving
them in two steps. -/
theorem comp_mapConjoint (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  rw [mapConjoint_unit, mapConjoint_unit, mapConjoint_unit]
  exact F.comp_mapUnit_vcomp_mapCell G C.unit _ _ _ _

private theorem mapComp_hcomp_unit_conjoint (F : LaxDoubleFunctor D E)
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C : Conjoint f) (G : Conjoint g) :
    vcomp (hcomp
        (vcomp (F.mapUnit b) (F.mapCell G.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id b)))
        (cellId (F.mapLoose C.loose)))
        (F.mapComp G.loose C.loose) (Category.comp_id _) (Category.id_comp _) =
      vcomp (Globular.whiskerRight (F.mapUnit b) (F.mapLoose C.loose))
        (vcomp (F.mapComp (looseId b) C.loose) (F.mapCell (hcomp G.unit (cellId C.loose)))
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
        (Category.id_comp _) (Category.id_comp _) := by
  have hnat :
      vcomp (hcomp ((F.mapCell G.unit).cast rfl (F.map_id b)) (cellId (F.mapLoose C.loose)))
          (F.mapComp G.loose C.loose) (Category.comp_id _) (Category.id_comp _) =
        vcomp (F.mapComp (looseId b) C.loose) (F.mapCell (hcomp G.unit (cellId C.loose)))
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) := by
    have h := congrArg (Cell.cast · rfl (F.map_id a))
      (F.mapComp_naturality G.unit (cellId C.loose))
    rw [PseudoDoubleCategory.cast_vcomp, F.mapCell_id,
      show F.mapCell G.unit =
          ((F.mapCell G.unit).cast rfl (F.map_id b)).cast rfl (F.map_id b).symm from
        (Cell.cast_rfl _).symm.trans (Cell.cast_cast _ _ _ _ _).symm,
      PseudoDoubleCategory.hcomp_cast, PseudoDoubleCategory.vcomp_cast_left,
      PseudoDoubleCategory.cast_vcomp] at h
    exact h
  have hsplit :
      hcomp
          (vcomp (F.mapUnit b) (F.mapCell G.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id b)))
          (cellId (F.mapLoose C.loose)) =
        vcomp (Globular.whiskerRight (F.mapUnit b) (F.mapLoose C.loose))
          (hcomp ((F.mapCell G.unit).cast rfl (F.map_id b)) (cellId (F.mapLoose C.loose)))
          (Category.id_comp _) (Category.id_comp _) := by
    rw [Globular.whiskerRight_def]
    calc hcomp (vcomp (F.mapUnit b) (F.mapCell G.unit) _ _) (cellId (F.mapLoose C.loose))
        = hcomp (vcomp (F.mapUnit b) ((F.mapCell G.unit).cast rfl (F.map_id b))
              (Category.id_comp _) (Category.id_comp _))
            (vcomp (cellId (F.mapLoose C.loose)) (cellId (F.mapLoose C.loose))
              (Category.id_comp _) (Category.id_comp _)) := by
            rw [PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_cast_right]
      _ = _ := PseudoDoubleCategory.interchange _ _ _ _ _ _ _
  rw [hsplit, PseudoDoubleCategory.vcomp_assoc _ _ (F.mapComp G.loose C.loose)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.id_comp _),
    hnat,
    ← PseudoDoubleCategory.vcomp_assoc (Globular.whiskerRight (F.mapUnit b) (F.mapLoose C.loose))
      (F.mapComp (looseId b) C.loose) (F.mapCell (hcomp G.unit (cellId C.loose)))
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := (Category.id_comp _).trans (F.map_id a))]

/-- For conjoints `C : Conjoint f` and `G : Conjoint g`, the compositor `F.mapComp G.loose C.loose`
equals the forward cell of the canonical comparison isomorphism from
`(F.mapConjoint C).comp (F.mapConjoint G)` to `(F.mapConjoint (C.comp G)).cast (F.map_comp f g)`.
-/
theorem mapComp_conjoint_eq_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C : Conjoint f) (G : Conjoint g) :
    F.mapComp G.loose C.loose =
      (((F.mapConjoint C).comp (F.mapConjoint G)).uniqueUpToIso
        ((F.mapConjoint (C.comp G)).cast (F.map_comp f g))).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit ((F.mapConjoint C).comp (F.mapConjoint G))
    ((F.mapConjoint (C.comp G)).cast (F.map_comp f g)) (F.mapComp G.loose C.loose) ?_
  rw [Conjoint.cast_unit, mapConjoint_unit, Conjoint.comp_unit]
  dsimp only [mapConjoint, Conjoint.comp, Conjoint.cast]
  rw [PseudoDoubleCategory.vcomp_assoc _ _ (F.mapComp G.loose C.loose)
      (hf₁₂ := rfl) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.id_comp _),
    mapComp_hcomp_unit_conjoint,
    PseudoDoubleCategory.vcomp_assoc (vcomp (F.mapUnit a) (F.mapCell C.unit) _ _)
      (leftUnitorInv (F.mapLoose C.loose)) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.mapLoose C.loose))
      (Globular.whiskerRight (F.mapUnit b) (F.mapLoose C.loose)) _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (Globular.whiskerRight (F.mapUnit b) (F.mapLoose C.loose)) _ _)
      (F.mapComp (looseId b) C.loose) (F.mapCell (hcomp G.unit (cellId C.loose)))
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := (Category.id_comp _).trans (F.map_id a)),
    ← Globular.comp_def, ← Globular.comp_def, Globular.comp_assoc, F.mapUnit_left_inv C.loose,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit)
      (vcomp (F.mapGlobular (leftUnitorInv C.loose))
        (F.mapCell (hcomp G.unit (cellId C.loose))) _ _)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a))
      (hf₂₃ := rfl) (hg₂₃ := Category.comp_id _),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit)
      (F.mapGlobular (leftUnitorInv C.loose)) (F.mapCell (hcomp G.unit (cellId C.loose)))
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular,
    ← F.cast_mapCell_vcomp (vcomp C.unit (leftUnitorInv C.loose) _ _)
      (hcomp G.unit (cellId C.loose)) rfl (Category.id_comp _) (F.map_comp f g) rfl,
    PseudoDoubleCategory.vcomp_cast_right, PseudoDoubleCategory.cast_vcomp]

end

end LaxDoubleFunctor

end TauCeti
