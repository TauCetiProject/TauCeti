/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.CommSq
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Preservation of companions and conjoints by normal double functors

Normal lax and normal oplax double functors preserve companions and conjoints of tight arrows:
given a companion `C` of `f : a ⟶ b` and a normal lax double functor `F`, the loose arrow
`F.mapLoose C.loose` carries a companion `F.mapCompanion C` of `F.map f` whose unit and counit
are obtained by composing `F.mapCell C.unit` and `F.mapCell C.counit` with `F.mapUnit` and
`(F.mapUnitIso b).inv`. Dually, a normal oplax double functor produces `F.mapCompanion C` using
`(F.mapUnitIso a).inv` and `F.mapUnit b`, and similarly for conjoints.

On a pseudo double functor, both constructions agree, and in all cases preservation commutes with
canonical comparisons `uniqueUpToIso`, `cellOfCommSq`, tight frame casts, identities, and
composition of functors.

## Main declarations

* `TauCeti.LaxDoubleFunctor.mapCompanion` and `TauCeti.LaxDoubleFunctor.mapConjoint`: preservation
  of companions and conjoints by normal lax double functors, compatible with `uniqueUpToIso`,
  `cellOfCommSq`, identity (`id_mapCompanion`, `id_mapConjoint`), composition
  (`comp_mapCompanion`, `comp_mapConjoint`), and `cast`.
* `TauCeti.OplaxDoubleFunctor.mapCompanion` and `TauCeti.OplaxDoubleFunctor.mapConjoint`: dual
  preservation by normal oplax double functors.
* `TauCeti.PseudoDoubleFunctor.toLax_mapCompanion_eq_toOplax` and
  `TauCeti.PseudoDoubleFunctor.toLax_mapConjoint_eq_toOplax`: agreement of the lax and oplax
  constructions on pseudo double functors.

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
theorem mapCompanion_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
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
theorem mapCell_companion_cellOfCommSq (F : LaxDoubleFunctor D E) [F.IsNormal]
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
theorem mapConjoint_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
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
theorem mapCell_conjoint_cellOfCommSq (F : LaxDoubleFunctor D E) [F.IsNormal]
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

end

end LaxDoubleFunctor

namespace OplaxDoubleFunctor

section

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
  -- Reassociate, collapse `C.unit ≫ C.counit`, apply `mapUnit_naturality`, and cancel `mapUnitIso`.
  calc vcomp (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
          ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
        (vcomp (F.mapCell C.counit) (F.mapUnit b)
          (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
        (Category.id_comp _) (Category.comp_id _)
      = vcomp (F.mapUnitIso a).inv
          (vcomp (F.mapCell (vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f)))
            (F.mapUnit b) (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit)
              (vcomp (F.mapCell C.counit) (F.mapUnit b) _ _)
              (hf₁₂ := (Category.id_comp _).trans (F.map_id a)) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
              (hg₂₃ := Category.comp_id _)
              (hf := Category.id_comp _) (hg := Category.comp_id _)
              (hf' := Category.id_comp _) (hg' := Category.id_comp _),
            ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnit b)
              (hf₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
              (hg₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id f)))
              (hf₂₃ := Category.comp_id _) (hg₂₃ := (Category.comp_id _).trans (F.map_id b))
              (hf := Category.comp_id _) (hg := Category.comp_id _)
              (hf' := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
              (hg' := Category.comp_id _),
            ← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f)]
    _ = vcomp (F.mapUnitIso a).inv
          (vcomp (F.mapUnit a) (unitCell (F.map f)) (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [C.unit_vcomp_counit, F.mapUnit_naturality f]
    _ = unitCell (F.map f) := by
          rw [← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapUnit a)
              (unitCell (F.map f)) (Category.id_comp _) (Category.id_comp _)
              (Category.id_comp _) (Category.id_comp _),
            ← F.mapUnitIso_hom a, CellIso.inv_hom_id, PseudoDoubleCategory.id_vcomp]

private theorem mapCompanion_hcomp_unit_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp
      (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
            ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (F.mapUnit b)
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  set H : Globular (F.mapLoose (looseId a) ⊙ F.mapLoose C.loose)
      (F.mapLoose C.loose ⊙ F.mapLoose (looseId b)) :=
    (hcomp (F.mapCell C.unit) (F.mapCell C.counit)).cast (F.map_id a) (F.map_id b)
  have hcast :
      vcomp (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose C.loose))
        (vcomp (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
          (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))
          (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) =
        Globular.comp (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose C.loose))
          (Globular.comp H (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))) := by
    have hH : hcomp (F.mapCell C.unit) (F.mapCell C.counit) =
        H.cast (F.map_id a).symm (F.map_id b).symm := by simp [H]
    rw [hH, PseudoDoubleCategory.vcomp_cast_left,
      ← PseudoDoubleCategory.cast_vcomp _ _ (Category.id_comp _) (Category.id_comp _)
        (F.map_id a).symm rfl,
      PseudoDoubleCategory.vcomp_cast_right, ← Globular.comp_def, ← Globular.comp_def]
  have hnat :
      Globular.comp (F.mapComp (looseId a) C.loose) H =
        Globular.comp (F.mapGlobular (hcomp C.unit C.counit)) (F.mapComp C.loose (looseId b)) := by
    have h := congrArg (Cell.cast · (F.map_id a) (F.map_id b))
      (F.mapComp_naturality C.unit C.counit).symm
    rw [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.cast_vcomp,
      F.mapCell_globular (hcomp C.unit C.counit), PseudoDoubleCategory.vcomp_cast_left] at h
    simpa only [H, Globular.comp_def, PseudoDoubleCategory.vcomp_cast_right] using h
  -- Interchange into `Globular.comp`, absorb `leftUnitorInv` via `mapUnitIso_inv_left`, push
  -- `mapComp` right via `hnat`, absorb `rightUnitor` via `F.mapUnit_right`, then collapse `C`.
  rw [PseudoDoubleCategory.hcomp_vcomp_vcomp_three, hcast,
    ← Globular.comp_def (leftUnitorInv (F.mapLoose C.loose)),
    ← Globular.comp_def (Globular.comp (leftUnitorInv (F.mapLoose C.loose)) _),
    ← Globular.comp_assoc (leftUnitorInv (F.mapLoose C.loose)),
    F.mapUnitIso_inv_left C.loose,
    Globular.comp_assoc (F.mapGlobular (leftUnitorInv C.loose)) (F.mapComp (looseId a) C.loose),
    ← Globular.comp_assoc (F.mapComp (looseId a) C.loose) H, hnat,
    Globular.comp_assoc (F.mapGlobular (hcomp C.unit C.counit)) (F.mapComp C.loose (looseId b)),
    Globular.comp_assoc (F.mapGlobular (leftUnitorInv C.loose)),
    Globular.comp_assoc (F.mapGlobular (hcomp C.unit C.counit)),
    Globular.comp_assoc (F.mapComp C.loose (looseId b)),
    F.mapUnit_right C.loose, ← F.mapGlobular_comp, ← F.mapGlobular_comp,
    ← Globular.comp_assoc, Globular.comp_def, Globular.comp_def,
    C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor,
    PrelaxDoubleFunctor.mapGlobular_cellId]

/-- A normal oplax double functor sends a companion of `f` to a companion of `F.map f`.
Exposed so `loose` computes to `F.mapLoose C.loose` in downstream signatures. -/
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

@[simp] theorem mapCompanion_loose (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := rfl

@[simp] theorem mapCompanion_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit = vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) := rfl

@[simp] theorem mapCompanion_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit = vcomp (F.mapCell C.counit) (F.mapUnit b)
      (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) := rfl

@[simp] theorem mapCompanion_cast (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by subst h; simp

/-- Preserving companions commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapCompanion_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, C₁.unit_vcomp_uniqueUpToIso_hom]

/-- A normal oplax double functor maps `Companion.cellOfCommSq` to the canonical cell between
preserved companions for the mapped commutative square. -/
theorem mapCell_companion_cellOfCommSq (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    F.mapCell (Companion.cellOfCommSq C₁ C₂ sq) =
      Companion.cellOfCommSq (F.mapCompanion C₁) (F.mapCompanion C₂)
        (by rw [← F.map_comp, sq, F.map_comp]) := by
  refine Companion.eq_cellOfCommSq_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ _ ?_
  dsimp only [mapCompanion]
  calc vcomp (vcomp (F.mapUnitIso a₁).inv (F.mapCell C₁.unit)
          ((Category.id_comp _).trans (F.map_id a₁)) (Category.id_comp _))
        (F.mapCell (Companion.cellOfCommSq C₁ C₂ sq)) (Category.id_comp (F.map h))
        (by rw [← F.map_comp, sq, F.map_comp])
      = vcomp (F.mapUnitIso a₁).inv (F.mapCell (vcomp C₁.unit (Companion.cellOfCommSq C₁ C₂ sq)
          (Category.id_comp h) sq)) (Category.id_comp (F.map h))
          ((Category.id_comp _).trans (F.map_comp h f₂)) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a₁).inv (F.mapCell C₁.unit)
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
          (vcomp (F.mapUnitIso a₂).inv (F.mapCell C₂.unit)
            ((Category.id_comp _).trans (F.map_id a₂)) (Category.id_comp _))
          (Category.comp_id (F.map h)) rfl := by
          rw [Companion.unit_vcomp_cellOfCommSq,
            F.mapCell_vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl,
            ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a₁).inv (F.mapCell (unitCell h))
              (F.mapCell C₂.unit)
              (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id h)))
              (hg₂₃ := (F.map_comp _ _).symm)
              (hf := (congrArg (F.map h ≫ ·) (F.map_id a₂)).trans (Category.comp_id (F.map h)))
              (hg := rfl)
              (hf' := Category.id_comp (F.map h))
              (hg' := (Category.id_comp _).trans (F.map_comp h f₂)),
            ← F.mapUnitIso_inv_naturality h,
            PseudoDoubleCategory.vcomp_assoc (unitCell (F.map h)) (F.mapUnitIso a₂).inv
              (F.mapCell C₂.unit) (Category.comp_id _) (Category.comp_id _)
              ((Category.id_comp _).trans (F.map_id a₂)) (Category.id_comp _)]

/-- The identity oplax double functor preserves companions strictly. -/
@[simp] theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (OplaxDoubleFunctor.id D).mapCompanion C = C := by
  refine Companion.ext_of_counit rfl ?_
  rw [mapCompanion_counit]
  dsimp only [OplaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.vcomp_id C.counit)

/-- Preserving companions along a composite of normal oplax double functors agrees with preserving
them in two steps. -/
theorem comp_mapCompanion (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  rw [mapCompanion_counit, mapCompanion_counit, mapCompanion_counit]
  exact F.mapCell_vcomp_comp_mapUnit G C.counit _ _ _ _

private theorem mapConjoint_unit_vcomp_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    vcomp
      (vcomp (F.mapUnitIso a).inv (F.mapCell G.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
      (vcomp (F.mapCell G.counit) (F.mapUnit b)
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  -- Reassociate, collapse `G.unit ≫ G.counit`, apply `mapUnit_naturality`, and cancel `mapUnitIso`.
  calc vcomp (vcomp (F.mapUnitIso a).inv (F.mapCell G.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
        (vcomp (F.mapCell G.counit) (F.mapUnit b)
          ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
        (Category.comp_id _) (Category.id_comp _)
      = vcomp (F.mapUnitIso a).inv
          (vcomp (F.mapCell (vcomp G.unit G.counit (Category.comp_id f) (Category.id_comp f)))
            (F.mapUnit b) (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell G.unit)
              (vcomp (F.mapCell G.counit) (F.mapUnit b) _ _)
              (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a))
              (hf₂₃ := Category.comp_id _)
              (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
              (hf := Category.comp_id _) (hg := Category.id_comp _)
              (hf' := Category.id_comp _) (hg' := Category.id_comp _),
            ← PseudoDoubleCategory.vcomp_assoc (F.mapCell G.unit) (F.mapCell G.counit) (F.mapUnit b)
              (hf₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id f)))
              (hg₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
              (hf₂₃ := (Category.comp_id _).trans (F.map_id b)) (hg₂₃ := Category.comp_id _)
              (hf := Category.comp_id _) (hg := Category.comp_id _) (hf' := Category.comp_id _)
              (hg' := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f))),
            ← F.mapCell_vcomp G.unit G.counit (Category.comp_id f) (Category.id_comp f)]
    _ = vcomp (F.mapUnitIso a).inv
          (vcomp (F.mapUnit a) (unitCell (F.map f)) (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [G.unit_vcomp_counit, F.mapUnit_naturality f]
    _ = unitCell (F.map f) := by
          rw [← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapUnit a)
              (unitCell (F.map f)) (Category.id_comp _) (Category.id_comp _)
              (Category.id_comp _) (Category.id_comp _),
            ← F.mapUnitIso_hom a, CellIso.inv_hom_id, PseudoDoubleCategory.id_vcomp]

private theorem mapConjoint_counit_hcomp_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    vcomp
      (vcomp (rightUnitorInv (F.mapLoose G.loose))
        (hcomp
          (vcomp (F.mapCell G.counit) (F.mapUnit b)
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
          (vcomp (F.mapUnitIso a).inv (F.mapCell G.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose G.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose G.loose) := by
  set H : Globular (F.mapLoose G.loose ⊙ F.mapLoose (looseId a))
      (F.mapLoose (looseId b) ⊙ F.mapLoose G.loose) :=
    (hcomp (F.mapCell G.counit) (F.mapCell G.unit)).cast (F.map_id b) (F.map_id a)
  have hcast :
      vcomp (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnitIso a).inv)
        (vcomp (hcomp (F.mapCell G.counit) (F.mapCell G.unit))
          (Globular.whiskerRight (F.mapUnit b) (F.mapLoose G.loose))
          ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) =
        Globular.comp (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnitIso a).inv)
          (Globular.comp H (Globular.whiskerRight (F.mapUnit b) (F.mapLoose G.loose))) := by
    have hH : hcomp (F.mapCell G.counit) (F.mapCell G.unit) =
        H.cast (F.map_id b).symm (F.map_id a).symm := by simp [H]
    rw [hH, PseudoDoubleCategory.vcomp_cast_left,
      ← PseudoDoubleCategory.cast_vcomp _ _ (Category.id_comp _) (Category.id_comp _)
        rfl (F.map_id a).symm,
      PseudoDoubleCategory.vcomp_cast_right, ← Globular.comp_def, ← Globular.comp_def]
  have hnat :
      Globular.comp (F.mapComp G.loose (looseId a)) H =
        Globular.comp (F.mapGlobular (hcomp G.counit G.unit)) (F.mapComp (looseId b) G.loose) := by
    have h := congrArg (Cell.cast · (F.map_id b) (F.map_id a))
      (F.mapComp_naturality G.counit G.unit).symm
    rw [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.cast_vcomp,
      F.mapCell_globular (hcomp G.counit G.unit), PseudoDoubleCategory.vcomp_cast_left] at h
    simpa only [H, Globular.comp_def, PseudoDoubleCategory.vcomp_cast_right] using h
  -- Interchange into `Globular.comp`, absorb `rightUnitorInv` via `mapUnitIso_inv_right`, push
  -- `mapComp` right via `hnat`, absorb `leftUnitor` via `F.mapUnit_left`, then collapse `G`.
  rw [PseudoDoubleCategory.hcomp_vcomp_vcomp_three_symm, hcast,
    ← Globular.comp_def (rightUnitorInv (F.mapLoose G.loose)),
    ← Globular.comp_def (Globular.comp (rightUnitorInv (F.mapLoose G.loose)) _),
    ← Globular.comp_assoc (rightUnitorInv (F.mapLoose G.loose)),
    F.mapUnitIso_inv_right G.loose,
    Globular.comp_assoc (F.mapGlobular (rightUnitorInv G.loose)) (F.mapComp G.loose (looseId a)),
    ← Globular.comp_assoc (F.mapComp G.loose (looseId a)) H, hnat,
    Globular.comp_assoc (F.mapGlobular (hcomp G.counit G.unit)) (F.mapComp (looseId b) G.loose),
    Globular.comp_assoc (F.mapGlobular (rightUnitorInv G.loose)),
    Globular.comp_assoc (F.mapGlobular (hcomp G.counit G.unit)),
    Globular.comp_assoc (F.mapComp (looseId b) G.loose),
    F.mapUnit_left G.loose, ← F.mapGlobular_comp, ← F.mapGlobular_comp,
    ← Globular.comp_assoc, Globular.comp_def, Globular.comp_def,
    G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor,
    PrelaxDoubleFunctor.mapGlobular_cellId]

/-- A normal oplax double functor sends a conjoint of `f` to a conjoint of `F.map f`.
Exposed so `loose` computes to `F.mapLoose G.loose` in downstream signatures. -/
@[expose] noncomputable def mapConjoint (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose G.loose
  counit := vcomp (F.mapCell G.counit) (F.mapUnit b)
    ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
  unit := vcomp (F.mapUnitIso a).inv (F.mapCell G.unit)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F G
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_counit_hcomp_unit F G

@[simp] theorem mapConjoint_loose (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := rfl

@[simp] theorem mapConjoint_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).unit = vcomp (F.mapUnitIso a).inv (F.mapCell G.unit)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) := rfl

@[simp] theorem mapConjoint_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).counit = vcomp (F.mapCell G.counit) (F.mapUnit b)
      ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) := rfl

@[simp] theorem mapConjoint_cast (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by subst h; simp

/-- Preserving conjoints commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapConjoint_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ ?_
  dsimp only [mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell G₁.unit)
      (F.mapGlobular (G₁.uniqueUpToIso G₂).hom)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, G₁.unit_vcomp_uniqueUpToIso_hom]

/-- A normal oplax double functor maps `Conjoint.cellOfCommSq` to the canonical cell between
preserved conjoints for the mapped commutative square. -/
theorem mapCell_conjoint_cellOfCommSq (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    F.mapCell (Conjoint.cellOfCommSq G₁ G₂ sq) =
      Conjoint.cellOfCommSq (F.mapConjoint G₁) (F.mapConjoint G₂)
        (by rw [← F.map_comp, sq, F.map_comp]) := by
  refine Conjoint.eq_cellOfCommSq_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ _ ?_
  dsimp only [mapConjoint]
  calc vcomp (vcomp (F.mapUnitIso a₁).inv (F.mapCell G₁.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₁)))
        (F.mapCell (Conjoint.cellOfCommSq G₁ G₂ sq))
        (by rw [← F.map_comp, sq, F.map_comp]) (Category.id_comp (F.map h))
      = vcomp (F.mapUnitIso a₁).inv (F.mapCell (vcomp G₁.unit (Conjoint.cellOfCommSq G₁ G₂ sq)
          sq (Category.id_comp h))) ((Category.id_comp _).trans (F.map_comp h f₂))
          (Category.id_comp (F.map h)) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a₁).inv (F.mapCell G₁.unit)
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
          (vcomp (F.mapUnitIso a₂).inv (F.mapCell G₂.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₂)))
          rfl (Category.comp_id (F.map h)) := by
          rw [Conjoint.unit_vcomp_cellOfCommSq,
            F.mapCell_vcomp (unitCell h) G₂.unit rfl (Category.comp_id h),
            ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a₁).inv (F.mapCell (unitCell h))
              (F.mapCell G₂.unit)
              (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm)
              (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id h)))
              (hf := rfl)
              (hg := (congrArg (F.map h ≫ ·) (F.map_id a₂)).trans (Category.comp_id (F.map h)))
              (hf' := (Category.id_comp _).trans (F.map_comp h f₂))
              (hg' := Category.id_comp (F.map h)),
            ← F.mapUnitIso_inv_naturality h,
            PseudoDoubleCategory.vcomp_assoc (unitCell (F.map h)) (F.mapUnitIso a₂).inv
              (F.mapCell G₂.unit) (Category.comp_id _) (Category.comp_id _)
              (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₂))]

/-- The identity oplax double functor preserves conjoints strictly. -/
@[simp] theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (OplaxDoubleFunctor.id D).mapConjoint G = G := by
  refine Conjoint.ext_of_counit rfl ?_
  rw [mapConjoint_counit]
  dsimp only [OplaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.vcomp_id G.counit)

/-- Preserving conjoints along a composite of normal oplax double functors agrees with preserving
them in two steps. -/
theorem comp_mapConjoint (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_counit rfl (heq_of_eq ?_)
  rw [mapConjoint_counit, mapConjoint_counit, mapConjoint_counit]
  exact F.mapCell_vcomp_comp_mapUnit G C.counit _ _ _ _

end

end OplaxDoubleFunctor

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- For a pseudo double functor, the lax and oplax preserved companions coincide. -/
theorem toLax_mapCompanion_eq_toOplax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.toLax.mapCompanion C = F.toOplax.mapCompanion C := by
  refine Companion.ext_of_unit rfl ?_
  rw [LaxDoubleFunctor.mapCompanion_unit, OplaxDoubleFunctor.mapCompanion_unit,
    toLax_mapUnit, toOplax_mapUnitIso_inv, toLax_mapCell, toOplax_mapCell]
  exact PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ _ _

/-- For a pseudo double functor, the lax and oplax preserved conjoints coincide. -/
theorem toLax_mapConjoint_eq_toOplax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    F.toLax.mapConjoint G = F.toOplax.mapConjoint G := by
  refine Conjoint.ext_of_unit rfl ?_
  rw [LaxDoubleFunctor.mapConjoint_unit, OplaxDoubleFunctor.mapConjoint_unit,
    toLax_mapUnit, toOplax_mapUnitIso_inv, toLax_mapCell, toOplax_mapCell]
  exact PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ _ _

end PseudoDoubleFunctor

end TauCeti
