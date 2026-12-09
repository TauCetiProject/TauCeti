/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The adjunction between companion and conjoint

In a pseudo double category `D`, a companion `F : Companion f` and a conjoint `G : Conjoint f` of
the same tight arrow `f : a ⟶ b` form an adjunction `F.loose ⊣ G.loose` in `LooseBicat D`, with
unit pasted from `F.unit` and `G.unit` and counit pasted from `G.counit` and `F.counit`.

For a tight isomorphism `e : a ≅ b`, companions of `e.hom` and `e.inv` form an adjoint equivalence
in `LooseBicat D` (`Companion.toEquivalence`), and pre/post-composition with a companion–conjoint
pair yields ordinary adjunctions on globular hom-categories (`Companion.postcompAdjunction`,
`Companion.precompAdjunction`).

## Main declarations

* `TauCeti.Companion.adjunction`: the bicategorical adjunction `F.loose ⊣ G.loose` in
  `LooseBicat D`, together with `TauCeti.Companion.adjunction_id` and
  `TauCeti.Companion.adjunction_comp`.
* `TauCeti.Companion.toEquivalence`: adjoint equivalence in `LooseBicat D` between companions of
  a tight isomorphism and its inverse.
* `TauCeti.Companion.postcompAdjunction` and `TauCeti.Companion.precompAdjunction`: whiskering
  adjunctions between globular hom-categories.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.3.
* M. Grandis and R. Paré, *Adjoints for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §1.2.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace Companion

/-! ### The adjunction `f_! ⊣ f^*` -/

private theorem adjunction_left_triangle_mid {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp F.unit (hcomp G.unit (cellId F.loose)))
      (hcomp (cellId F.loose)
        (vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
          (Category.id_comp _) (Category.id_comp _)))
      (Category.id_comp _) (Category.id_comp _) =
    vcomp (hcomp (cellId (looseId a)) (leftUnitor F.loose))
      (hcomp F.unit F.counit) (Category.id_comp _) (Category.id_comp _) := by
  rw [hcomp_cellId_vcomp, ← globular_vcomp_vcomp,
    ← PseudoDoubleCategory.interchange F.unit (cellId F.loose) _ _
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange G.unit G.counit (cellId F.loose) F.counit
      (Category.comp_id f) (Category.id_comp f) (Category.id_comp _),
    G.unit_vcomp_counit, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange F.unit (cellId F.loose) _ (leftUnitor (looseId b))
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.leftUnitor_naturality F.counit,
    ← PseudoDoubleCategory.interchange (cellId (looseId a)) F.unit (leftUnitor F.loose) F.counit
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp]

private theorem adjunction_left_triangle {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
          (Category.id_comp _) (Category.id_comp _)) (cellId F.loose))
        (vcomp (associator F.loose G.loose F.loose)
          (hcomp (cellId F.loose)
            (vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
              (Category.id_comp _) (Category.id_comp _)))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
        (Category.id_comp _) (Category.id_comp _) := by
  have h1 :
      vcomp (hcomp (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
          (Category.id_comp _) (Category.id_comp _)) (cellId F.loose))
        (associator F.loose G.loose F.loose) (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp (hcomp (leftUnitorInv (looseId a)) (cellId F.loose))
          (associator (looseId a) (looseId a) F.loose) (Category.id_comp _) (Category.id_comp _))
        (hcomp F.unit (hcomp G.unit (cellId F.loose)))
        (Category.id_comp _) (Category.id_comp _) := by
    rw [hcomp_vcomp_cellId, globular_vcomp_vcomp,
      PseudoDoubleCategory.associator_naturality F.unit G.unit (cellId F.loose),
      ← globular_vcomp_vcomp]
  have h3 :
      vcomp (vcomp (hcomp (leftUnitorInv (looseId a)) (cellId F.loose))
          (associator (looseId a) (looseId a) F.loose) (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId (looseId a)) (leftUnitor F.loose))
        (Category.id_comp _) (Category.id_comp _) =
      cellId (looseId a ⊙ F.loose) := by
    rw [globular_vcomp_vcomp, PseudoDoubleCategory.triangle,
      leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
      ← PseudoDoubleCategory.interchange _ _ (cellId F.loose) (cellId F.loose)
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
      PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.hcomp_cellId]
  have h2 := adjunction_left_triangle_mid F G
  simp only [← Globular.comp_def] at h1 h2 h3 ⊢
  rw [← Globular.comp_assoc, h1, Globular.comp_assoc, h2, ← Globular.comp_assoc, h3,
    Globular.comp_def, PseudoDoubleCategory.id_vcomp, F.hcomp_unit_counit, ← Globular.comp_def]

private theorem adjunction_right_triangle_mid {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp (hcomp (cellId G.loose) F.unit) G.unit)
      (hcomp (vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
          (Category.id_comp _) (Category.id_comp _))
        (cellId G.loose))
      (Category.id_comp _) (Category.id_comp _) =
    vcomp (hcomp (rightUnitor G.loose) (cellId (looseId a)))
      (hcomp G.counit G.unit) (Category.id_comp _) (Category.id_comp _) := by
  rw [hcomp_vcomp_cellId, ← globular_vcomp_vcomp,
    ← PseudoDoubleCategory.interchange _ _ G.unit (cellId G.loose)
      (Category.id_comp _) (Category.comp_id _) (Category.comp_id _),
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange (cellId G.loose) G.counit F.unit F.counit
      (Category.id_comp _) (Category.id_comp f) (Category.comp_id f),
    PseudoDoubleCategory.id_vcomp, F.unit_vcomp_counit,
    ← PseudoDoubleCategory.interchange _ (leftUnitor (looseId b)) G.unit (cellId G.loose)
      (Category.id_comp _) (Category.comp_id _) (Category.comp_id _),
    PseudoDoubleCategory.vcomp_id, leftUnitor_looseId_eq_rightUnitor_looseId,
    PseudoDoubleCategory.rightUnitor_naturality G.counit,
    ← PseudoDoubleCategory.interchange (rightUnitor G.loose) G.counit (cellId (looseId a)) G.unit
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp]

private theorem adjunction_right_triangle {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp (cellId G.loose)
          (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
            (Category.id_comp _) (Category.id_comp _)))
        (vcomp (associatorInv G.loose F.loose G.loose)
          (hcomp (vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
            (Category.id_comp _) (Category.id_comp _)) (cellId G.loose))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (rightUnitor G.loose) (leftUnitorInv G.loose)
        (Category.id_comp _) (Category.id_comp _) := by
  have h1 :
      vcomp (hcomp (cellId G.loose)
          (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
            (Category.id_comp _) (Category.id_comp _)))
        (associatorInv G.loose F.loose G.loose) (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp (hcomp (cellId G.loose) (leftUnitorInv (looseId a)))
          (associatorInv G.loose (looseId a) (looseId a))
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (hcomp (cellId G.loose) F.unit) G.unit)
        (Category.id_comp _) (Category.id_comp _) := by
    rw [hcomp_cellId_vcomp, globular_vcomp_vcomp,
      PseudoDoubleCategory.associatorInv_naturality (cellId G.loose) F.unit G.unit,
      ← globular_vcomp_vcomp]
  have h3 :
      vcomp (vcomp (hcomp (cellId G.loose) (leftUnitorInv (looseId a)))
          (associatorInv G.loose (looseId a) (looseId a))
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (rightUnitor G.loose) (cellId (looseId a)))
        (Category.id_comp _) (Category.id_comp _) =
      cellId (G.loose ⊙ looseId a) := by
    rw [globular_vcomp_vcomp, PseudoDoubleCategory.triangle_assoc_comp_right,
      ← PseudoDoubleCategory.interchange (cellId G.loose) (cellId G.loose)
        (leftUnitorInv (looseId a)) (leftUnitor (looseId a))
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.leftUnitorInv_vcomp,
      PseudoDoubleCategory.hcomp_cellId]
  have h2 := adjunction_right_triangle_mid F G
  simp only [← Globular.comp_def] at h1 h2 h3 ⊢
  rw [← Globular.comp_assoc, h1, Globular.comp_assoc, h2, ← Globular.comp_assoc, h3,
    Globular.comp_def, PseudoDoubleCategory.id_vcomp, G.hcomp_counit_unit, ← Globular.comp_def]

private def adjunctionUnit {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (𝟙 (⟨a⟩ : LooseBicat D) : (⟨a⟩ : LooseBicat D) ⟶ ⟨a⟩) ⟶
      (F.loose : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩) ≫ (G.loose : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩) :=
  vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
    (Category.id_comp _) (Category.id_comp _)

private def adjunctionCounit {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (G.loose : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩) ≫ (F.loose : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩) ⟶
      𝟙 (⟨b⟩ : LooseBicat D) :=
  vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
    (Category.id_comp _) (Category.id_comp _)

/-- A companion `F` and a conjoint `G` of the same tight arrow `f : a ⟶ b` form an adjunction
`F.loose ⊣ G.loose` in `LooseBicat D`. -/
def adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose G.loose where
  unit := adjunctionUnit F G
  counit := adjunctionCounit F G
  left_triangle := by
    rw [Bicategory.leftZigzag_eq]
    simpa only [adjunctionUnit, adjunctionCounit, LooseBicat.hom_comp_def,
      LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv, LooseBicat.associator_hom,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def] using adjunction_left_triangle F G
  right_triangle := by
    rw [Bicategory.rightZigzag_eq]
    simpa only [adjunctionUnit, adjunctionCounit, LooseBicat.hom_comp_def,
      LooseBicat.rightUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.associator_inv,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def] using adjunction_right_triangle F G

@[simp]
theorem adjunction_unit {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (F.adjunction G).unit =
      vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (Category.id_comp _) (Category.id_comp _) := (rfl)

@[simp]
theorem adjunction_counit {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (F.adjunction G).counit =
      vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
        (Category.id_comp _) (Category.id_comp _) := (rfl)

/-- The canonical companion–conjoint adjunction of the identity arrow is the identity adjunction
in `LooseBicat D`. -/
@[simp]
theorem adjunction_id (a : D) :
    (Companion.id a).adjunction (Conjoint.id a) =
      Bicategory.Adjunction.id (⟨a⟩ : LooseBicat D) := by
  ext
  · simp only [adjunction_unit, Companion.id_unit, Conjoint.id_unit,
      Companion.id_loose, Conjoint.id_loose,
      PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.vcomp_id,
      leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
      Bicategory.Adjunction.id, LooseBicat.rightUnitor_inv]
    -- `rightUnitorInv` depends on `m` in its type, so `LooseBicat.id_def` cannot rewrite inside it.
    rfl
  · simp only [adjunction_counit, Companion.id_counit, Conjoint.id_counit,
      Companion.id_loose, Conjoint.id_loose,
      PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.id_vcomp,
      leftUnitor_looseId_eq_rightUnitor_looseId,
      Bicategory.Adjunction.id, LooseBicat.rightUnitor_hom]
    -- `rightUnitor` depends on `m` in its type, so `LooseBicat.id_def` cannot rewrite inside it.
    rfl

private theorem adjunction_comp_unit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (G₁ : Conjoint f) (F₂ : Companion g) (G₂ : Conjoint g) :
    ((F₁.comp F₂).adjunction (G₁.comp G₂)).unit =
      ((F₁.adjunction G₁).comp (F₂.adjunction G₂)).unit := by
  rw [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit_eq]
  simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
  rw [adjunction_unit (F₁.comp F₂) (G₁.comp G₂)]
  simp only [comp_unit, Conjoint.comp_unit, comp_loose, Conjoint.comp_loose]
  rw [PseudoDoubleCategory.interchange _ (hcomp (cellId F₁.loose) F₂.unit) _
      (hcomp G₂.unit (cellId G₁.loose)) (Category.id_comp _) rfl (Category.id_comp _),
    PseudoDoubleCategory.interchange F₁.unit (rightUnitorInv F₁.loose) G₁.unit
      (leftUnitorInv G₁.loose) (Category.comp_id _) (Category.comp_id f) (Category.comp_id _),
    globular_vcomp_vcomp (hcomp F₁.unit G₁.unit),
    ← globular_vcomp_vcomp (leftUnitorInv (looseId a)) (hcomp F₁.unit G₁.unit),
    ← adjunction_unit F₁ G₁]
  have hpull : hcomp F₂.unit G₂.unit =
      vcomp (leftUnitor (looseId b)) (F₂.adjunction G₂).unit
        (Category.id_comp _) (Category.id_comp _) := by
    rw [adjunction_unit, ← globular_vcomp_vcomp]
    simp only [PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp]
  have hfront :
      vcomp (hcomp (rightUnitorInv F₁.loose) (leftUnitorInv G₁.loose))
        (vcomp (associatorInv (F₁.loose ⊙ looseId b) (looseId b) G₁.loose)
          (vcomp (hcomp (associator F₁.loose (looseId b) (looseId b)) (cellId G₁.loose))
            (hcomp (hcomp (cellId F₁.loose) (leftUnitor (looseId b))) (cellId G₁.loose))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (rightUnitorInv F₁.loose) (cellId G₁.loose) := by
    rw [← hcomp_vcomp_cellId, PseudoDoubleCategory.triangle,
      hcomp_eq_vcomp_right (rightUnitorInv F₁.loose) (leftUnitorInv G₁.loose),
      globular_vcomp_vcomp, ← globular_vcomp_vcomp (hcomp _ (leftUnitorInv G₁.loose)),
      PseudoDoubleCategory.triangle_assoc_comp_left_inv,
      ← hcomp_vcomp_cellId]
    have hnat := PseudoDoubleCategory.rightUnitorInv_naturality (rightUnitor F₁.loose)
    rw [PseudoDoubleCategory.unitCell_id] at hnat
    rw [← hnat, PseudoDoubleCategory.rightUnitor_vcomp_inv,
      PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.vcomp_id]
  rw [hcomp_hcomp_eq_associatorInv_vcomp (hcomp (cellId F₁.loose) F₂.unit) G₂.unit
      (cellId G₁.loose),
    hcomp_hcomp_eq_associator_vcomp (cellId F₁.loose) F₂.unit G₂.unit,
    hpull, hcomp_cellId_vcomp, hcomp_vcomp_cellId, hcomp_vcomp_cellId, hcomp_vcomp_cellId]
  simp only [← Globular.comp_def, Globular.comp_assoc] at hfront ⊢
  rw [← Globular.comp_assoc, ← Globular.comp_assoc] at hfront
  congr 1
  rw [← Globular.comp_assoc, ← Globular.comp_assoc, ← Globular.comp_assoc, hfront]
  -- `F₁.loose ≫ F₂.loose` is definitionally `F₁.loose ⊙ F₂.loose` inside `associator`.
  rfl

private theorem adjunction_comp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (G₁ : Conjoint f) (F₂ : Companion g) (G₂ : Conjoint g) :
    ((F₁.comp F₂).adjunction (G₁.comp G₂)).counit =
      ((F₁.adjunction G₁).comp (F₂.adjunction G₂)).counit := by
  rw [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit_eq]
  simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
  rw [adjunction_counit (F₁.comp F₂) (G₁.comp G₂)]
  simp only [comp_counit, Conjoint.comp_counit, comp_loose, Conjoint.comp_loose]
  rw [PseudoDoubleCategory.interchange _ G₂.counit _ F₂.counit
      (Category.comp_id _) rfl (Category.comp_id _),
    PseudoDoubleCategory.interchange _ (rightUnitor G₂.loose) _ (leftUnitor F₂.loose)
      (Category.comp_id _) (Category.comp_id f) (Category.comp_id _),
    globular_vcomp_vcomp _ (hcomp G₂.counit F₂.counit), ← adjunction_counit F₂ G₂]
  have hpull : hcomp G₁.counit F₁.counit =
      vcomp (F₁.adjunction G₁).counit (leftUnitorInv (looseId b))
        (Category.id_comp _) (Category.id_comp _) := by
    have hlu : vcomp (leftUnitor (looseId b)) (leftUnitorInv (looseId b))
        (Category.id_comp _) (Category.id_comp _) = cellId (looseId b ⊙ looseId b) :=
      PseudoDoubleCategory.leftUnitor_vcomp_inv (looseId b)
    rw [adjunction_counit, globular_vcomp_vcomp, hlu, PseudoDoubleCategory.vcomp_id]
  have hback :
      vcomp (hcomp (hcomp (cellId G₂.loose) (leftUnitorInv (looseId b))) (cellId F₂.loose))
        (vcomp (hcomp (associatorInv G₂.loose (looseId b) (looseId b)) (cellId F₂.loose))
          (vcomp (associator (G₂.loose ⊙ looseId b) (looseId b) F₂.loose)
            (hcomp (rightUnitor G₂.loose) (leftUnitor F₂.loose))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (rightUnitor G₂.loose) (cellId F₂.loose) := by
    rw [hcomp_eq_vcomp_left (rightUnitor G₂.loose) (leftUnitor F₂.loose),
      ← globular_vcomp_vcomp (associator _ _ _), PseudoDoubleCategory.triangle,
      ← globular_vcomp_vcomp, ← hcomp_vcomp_cellId,
      PseudoDoubleCategory.triangle_assoc_comp_left_inv, ← globular_vcomp_vcomp,
      ← hcomp_vcomp_cellId]
    have hnat := PseudoDoubleCategory.rightUnitor_naturality (rightUnitorInv G₂.loose)
    rw [PseudoDoubleCategory.unitCell_id] at hnat
    rw [hnat, PseudoDoubleCategory.rightUnitor_vcomp_inv,
      PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.id_vcomp]
  rw [hcomp_hcomp_eq_associatorInv_vcomp (hcomp (cellId G₂.loose) G₁.counit) F₁.counit
      (cellId F₂.loose),
    hcomp_hcomp_eq_associator_vcomp (cellId G₂.loose) G₁.counit F₁.counit,
    hpull, hcomp_cellId_vcomp, hcomp_vcomp_cellId, hcomp_vcomp_cellId, hcomp_vcomp_cellId]
  simp only [← Globular.comp_def, Globular.comp_assoc] at hback ⊢
  rw [← Globular.comp_assoc, ← Globular.comp_assoc] at hback
  congr 3
  rw [← Globular.comp_assoc, ← Globular.comp_assoc, ← Globular.comp_assoc, hback]

/-- The companion–conjoint adjunction sends compositions of companions and conjoints to the
composite adjunction in `LooseBicat D`. -/
@[simp]
theorem adjunction_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (G₁ : Conjoint f) (F₂ : Companion g) (G₂ : Conjoint g) :
    (F₁.comp F₂).adjunction (G₁.comp G₂) = (F₁.adjunction G₁).comp (F₂.adjunction G₂) := by
  ext
  · exact adjunction_comp_unit F₁ G₁ F₂ G₂
  · exact adjunction_comp_counit F₁ G₁ F₂ G₂

/-! ### Adjoint equivalence from companions of an isomorphism -/

/-- The canonical comparison from `Companion.id a` to `(F.comp F').cast e.hom_inv_id` equals
the unit of `F.adjunction (F'.toConjointInv e.symm)`. -/
theorem uniqueUpToIso_id_comp_hom_eq_adjunction_unit {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    ((Companion.id a).uniqueUpToIso ((F.comp F').cast e.hom_inv_id)).hom =
      (F.adjunction (F'.toConjointInv e.symm)).unit := by
  refine (Companion.eq_uniqueUpToIso_hom_of_unit (Companion.id a)
    ((F.comp F').cast e.hom_inv_id) _ ?_).symm
  rw [adjunction_unit]
  dsimp only [Companion.id, Companion.cast, Companion.comp, Companion.toConjointInv]
  rw [PseudoDoubleCategory.id_vcomp, leftUnitorInv_looseId_eq_rightUnitorInv_looseId]
  have hnat :
      vcomp (rightUnitorInv (looseId a)) (hcomp F.unit (unitCell e.hom))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _) :=
    (PseudoDoubleCategory.rightUnitorInv_naturality F.unit).symm
  have hsplit :
      hcomp F.unit (vcomp (unitCell e.symm.inv) F'.unit (Category.comp_id _) e.symm.inv_hom_id) =
        vcomp (hcomp F.unit (unitCell e.hom)) (hcomp (cellId F.loose) F'.unit)
          (Category.id_comp _) e.hom_inv_id := by
    rw [← PseudoDoubleCategory.interchange F.unit (cellId F.loose)
        (unitCell e.hom) F'.unit (Category.id_comp _) (Category.comp_id _) e.hom_inv_id,
      PseudoDoubleCategory.vcomp_id]
    -- `e.symm.inv` is definitionally `e.hom`.
    rfl
  rw [hsplit, ← globular_vcomp_vcomp, hnat]
  simp only [PseudoDoubleCategory.cast_vcomp]

/-- The canonical comparison from `(F'.comp F).cast e.inv_hom_id` to `Companion.id b` equals
the counit of `F.adjunction (F'.toConjointInv e.symm)`. -/
theorem uniqueUpToIso_comp_id_hom_eq_adjunction_counit {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (((F'.comp F).cast e.inv_hom_id).uniqueUpToIso (Companion.id b)).hom =
      (F.adjunction (F'.toConjointInv e.symm)).counit := by
  refine (Companion.eq_uniqueUpToIso_hom_of_counit ((F'.comp F).cast e.inv_hom_id)
    (Companion.id b) _ ?_).symm
  rw [adjunction_counit]
  dsimp only [Companion.id, Companion.cast, Companion.comp, Companion.toConjointInv]
  rw [PseudoDoubleCategory.vcomp_id]
  have hnat :
      vcomp (hcomp (unitCell e.hom) F.counit) (leftUnitor (looseId b))
          (Category.comp_id _) (Category.comp_id _) =
        vcomp (leftUnitor F.loose) F.counit (Category.id_comp _) (Category.comp_id _) :=
    PseudoDoubleCategory.leftUnitor_naturality F.counit
  have hsplit :
      hcomp (vcomp F'.counit (unitCell e.symm.inv) e.symm.hom_inv_id (Category.id_comp _))
          F.counit =
        vcomp (hcomp F'.counit (cellId F.loose)) (hcomp (unitCell e.hom) F.counit)
          e.inv_hom_id (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.interchange F'.counit (unitCell e.hom)
        (cellId F.loose) F.counit e.inv_hom_id (Category.id_comp _) (Category.id_comp _),
      PseudoDoubleCategory.id_vcomp]
    -- `e.symm.inv` is definitionally `e.hom`.
    rfl
  rw [hsplit, vcomp_vcomp_globular, hnat, ← vcomp_globular_vcomp]
  simp only [PseudoDoubleCategory.cast_vcomp]

/-- Companions of a tight isomorphism `e : a ≅ b` and its inverse form an adjoint equivalence
in `LooseBicat D`. -/
-- Body exposed so consumers can compute `hom` and `inv` definitionally.
@[expose] def toEquivalence {a b : D} (e : a ≅ b) (F : Companion e.hom) (F' : Companion e.inv) :
    Bicategory.Equivalence (B := LooseBicat D) ⟨a⟩ ⟨b⟩ :=
  let a' : LooseBicat D := ⟨a⟩
  let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := F.loose
  let g' : b' ⟶ a' := F'.loose
  let u : 𝟙 a' ≅ f' ≫ g' :=
    ((Companion.id a).uniqueUpToIso ((F.comp F').cast e.hom_inv_id)).toIso
  let c : g' ≫ f' ≅ 𝟙 b' :=
    (((F'.comp F).cast e.inv_hom_id).uniqueUpToIso (Companion.id b)).toIso
  { hom := f'
    inv := g'
    unit := u
    counit := c
    left_triangle := by
      ext
      have h : (Bicategory.leftZigzagIso u c).hom = Bicategory.leftZigzag u.hom c.hom :=
        Bicategory.leftZigzagIso_hom u c
      rw [Iso.trans_hom, Iso.symm_hom, h]
      dsimp only [u, c]
      rw [GlobularIso.toIso_hom, GlobularIso.toIso_hom,
        uniqueUpToIso_id_comp_hom_eq_adjunction_unit,
        uniqueUpToIso_comp_id_hom_eq_adjunction_counit]
      exact (F.adjunction (F'.toConjointInv e.symm)).left_triangle }

@[simp]
theorem toEquivalence_hom {a b : D} (e : a ≅ b) (F : Companion e.hom) (F' : Companion e.inv) :
    (F.toEquivalence e F').hom = F.loose := (rfl)

@[simp]
theorem toEquivalence_inv {a b : D} (e : a ≅ b) (F : Companion e.hom) (F' : Companion e.inv) :
    (F.toEquivalence e F').inv = F'.loose := (rfl)

/-- The unit hom of `Companion.toEquivalence` expressed as a canonical companion comparison. -/
theorem toEquivalence_unit_hom_eq_uniqueUpToIso {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (F.toEquivalence e F').unit.hom =
      ((Companion.id a).uniqueUpToIso ((F.comp F').cast e.hom_inv_id)).hom :=
  GlobularIso.toIso_hom _

/-- The unit hom of `Companion.toEquivalence` is the unit of
`F.adjunction (F'.toConjointInv e.symm)`. -/
@[simp]
theorem toEquivalence_unit_hom {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (F.toEquivalence e F').unit.hom = (F.adjunction (F'.toConjointInv e.symm)).unit :=
  (toEquivalence_unit_hom_eq_uniqueUpToIso e F F').trans
    (uniqueUpToIso_id_comp_hom_eq_adjunction_unit e F F')

@[simp]
theorem toEquivalence_unit_inv {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (F.toEquivalence e F').unit.inv =
      ((Companion.id a).uniqueUpToIso ((F.comp F').cast e.hom_inv_id)).inv :=
  GlobularIso.toIso_inv _

/-- The counit hom of `Companion.toEquivalence` expressed as a canonical companion comparison. -/
theorem toEquivalence_counit_hom_eq_uniqueUpToIso {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (F.toEquivalence e F').counit.hom =
      (((F'.comp F).cast e.inv_hom_id).uniqueUpToIso (Companion.id b)).hom :=
  GlobularIso.toIso_hom _

/-- The counit hom of `Companion.toEquivalence` is the counit of
`F.adjunction (F'.toConjointInv e.symm)`. -/
@[simp]
theorem toEquivalence_counit_hom {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (F.toEquivalence e F').counit.hom = (F.adjunction (F'.toConjointInv e.symm)).counit :=
  (toEquivalence_counit_hom_eq_uniqueUpToIso e F F').trans
    (uniqueUpToIso_comp_id_hom_eq_adjunction_counit e F F')

@[simp]
theorem toEquivalence_counit_inv {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (F.toEquivalence e F').counit.inv =
      (((F'.comp F).cast e.inv_hom_id).uniqueUpToIso (Companion.id b)).inv :=
  GlobularIso.toIso_inv _

/-- The underlying adjunction of `Companion.toEquivalence` is the companion–conjoint adjunction
with `F'.toConjointInv e.symm`. -/
@[simp]
theorem toEquivalence_adj {a b : D} (e : a ≅ b) (F : Companion e.hom) (F' : Companion e.inv) :
    (F.toEquivalence e F').adj = F.adjunction (F'.toConjointInv e.symm) := by
  ext
  · exact toEquivalence_unit_hom e F F'
  · exact toEquivalence_counit_hom e F F'

/-! ### Whiskering adjunctions on globular hom-categories -/

/-- Postcomposition with a companion is left adjoint to postcomposition with a conjoint of the
same tight arrow on each globular hom-category. -/
abbrev postcompAdjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) (x : D) :
    CategoryTheory.Adjunction
      (Bicategory.postcomp (B := LooseBicat D) ⟨x⟩ F.loose)
      (Bicategory.postcomp (B := LooseBicat D) ⟨x⟩ G.loose) :=
  (F.adjunction G).postcomp ⟨x⟩

/-- Precomposition with a conjoint is left adjoint to precomposition with a companion of the
same tight arrow on each globular hom-category. -/
abbrev precompAdjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) (y : D) :
    CategoryTheory.Adjunction
      (Bicategory.precomp (B := LooseBicat D) ⟨y⟩ G.loose)
      (Bicategory.precomp (B := LooseBicat D) ⟨y⟩ F.loose) :=
  (F.adjunction G).precomp ⟨y⟩

end Companion

end

end TauCeti
