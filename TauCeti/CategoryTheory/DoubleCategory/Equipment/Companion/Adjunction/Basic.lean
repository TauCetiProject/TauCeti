/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The companion–conjoint adjunction in the loose bicategory

In any pseudo double category `D`, a companion `F : Companion f` and a conjoint `G : Conjoint f`
of a tight arrow `f : a ⟶ b` form an adjunction `F.loose ⊣ G.loose` in the loose bicategory
`LooseBicat D`, functorial with respect to identities and composites of companions and conjoints.
Pre- and postcomposition adjunctions on the globular hom-categories `LooseHom` follow directly by
applying `Bicategory.Adjunction.postcomp` and `Bicategory.Adjunction.precomp` to `F.adjunction G`,
and companions of a tight isomorphism `e : a ≅ b` and its inverse `e.inv` assemble into an
adjoint equivalence `⟨a⟩ ≌ ⟨b⟩` in `LooseBicat D`.

For the converse constructions turning a right adjoint of a companion into a conjoint and a left
adjoint of a conjoint into a companion, see `Companion/Adjunction/ToConjoint.lean` and
`Companion/Adjunction/ToCompanion.lean`.

## Main declarations

* `TauCeti.Companion.adjunction`: the adjunction `F.loose ⊣ G.loose` in `LooseBicat D`.
* `TauCeti.Companion.adjunction_id`, `TauCeti.Companion.adjunction_comp`: compatibility of the
  companion–conjoint adjunction with identity and composite companions/conjoints.
* `TauCeti.Companion.equivalence`: an adjoint equivalence in `LooseBicat D` from companions of a
  tight isomorphism and its inverse.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.3 and §4.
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

-- Normalize bicategorical operations in `LooseBicat D` to double-category cell operations.
attribute [local simp] Globular.comp_def Globular.id_def
  Globular.whiskerLeft_def Globular.whiskerRight_def

-- Expand LooseBicat 2-cell operations into double-category cell operations.
local macro "looseBicat_to_cell" : tactic =>
  `(tactic| simp only [LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv,
    LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.id_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def])

-- Close a globular cell equality from a general bicategorical identity in LooseBicat D.
local macro "exact_looseBicat " h:term : tactic =>
  `(tactic| (have hbicat := $h
             simp only [LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
               LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv,
               LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
               LooseBicat.associator_hom, LooseBicat.associator_inv,
               LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
               Globular.comp_def, Globular.id_def,
               Globular.whiskerLeft_def, Globular.whiskerRight_def,
               globular_vcomp_vcomp] at hbicat ⊢
             exact hbicat))

namespace Companion

/-! ### The adjunction between companion and conjoint -/

private theorem adjunction_left_triangle_bicat {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) :
    ((λ_ (𝟙 a)).inv ▷ f ≫ (α_ (𝟙 a) (𝟙 a) f).hom) ≫
      (𝟙 a ◁ (λ_ f).hom ≫ (λ_ f).hom ≫ (ρ_ f).inv) =
      (λ_ f).hom ≫ (ρ_ f).inv := by
  bicategory

private theorem adjunction_left_triangle_pre {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
          (Category.id_comp _) (Category.id_comp _)) (cellId F.loose))
        (vcomp (associator F.loose G.loose F.loose)
          (hcomp (cellId F.loose) (vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
            (Category.id_comp _) (Category.id_comp _)))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp (hcomp (leftUnitorInv (looseId a)) (cellId F.loose))
          (associator (looseId a) (looseId a) F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp (cellId (looseId a)) (leftUnitor F.loose))
          (hcomp F.unit F.counit) (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  -- Split both whiskered composites via interchange, pull the associator past `F.unit` and
  -- `G.unit`, cancel `G.unit_vcomp_counit`, and slide `F.counit` past the left unitor.
  have hl : hcomp (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (Category.id_comp _) (Category.id_comp _)) (cellId F.loose) =
      vcomp (hcomp (leftUnitorInv (looseId a)) (cellId F.loose))
        (hcomp (hcomp F.unit G.unit) (cellId F.loose))
        (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _), PseudoDoubleCategory.id_vcomp]
  have hr : hcomp (cellId F.loose) (vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
        (Category.id_comp _) (Category.id_comp _)) =
      vcomp (hcomp (cellId F.loose) (hcomp G.counit F.counit))
        (hcomp (cellId F.loose) (leftUnitor (looseId b)))
        (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _), PseudoDoubleCategory.vcomp_id]
  rw [hl, hr]
  simp only [globular_vcomp_vcomp]
  rw [← globular_vcomp_vcomp (hcomp (hcomp F.unit G.unit) (cellId F.loose))
      (associator F.loose G.loose F.loose),
    PseudoDoubleCategory.associator_naturality F.unit G.unit (cellId F.loose),
    globular_vcomp_vcomp,
    ← globular_vcomp_vcomp (hcomp F.unit (hcomp G.unit (cellId F.loose)))
      (hcomp (cellId F.loose) (hcomp G.counit F.counit)),
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
      (Category.id_comp _), PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
      (Category.id_comp _), PseudoDoubleCategory.id_vcomp, G.unit_vcomp_counit,
    ← PseudoDoubleCategory.interchange F.unit (cellId F.loose)
      (hcomp (unitCell f) F.counit) (leftUnitor (looseId b))
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.leftUnitor_naturality F.counit,
    ← PseudoDoubleCategory.interchange (cellId (looseId a)) F.unit
      (leftUnitor F.loose) F.counit
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp]

private theorem adjunction_left_triangle {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Bicategory.leftZigzag (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩)
        (f := F.loose) (g := G.loose)
        (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
          (Category.id_comp _) (Category.id_comp _)) =
      (Bicategory.leftUnitor (B := LooseBicat D) F.loose).hom ≫
        (Bicategory.rightUnitor (B := LooseBicat D) F.loose).inv := by
  rw [Bicategory.leftZigzag_eq]
  looseBicat_to_cell
  rw [adjunction_left_triangle_pre F G, F.hcomp_unit_counit]
  exact_looseBicat adjunction_left_triangle_bicat (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose

private theorem adjunction_right_triangle_bicat {B : Type*} [Bicategory B] {a b : B} (g : b ⟶ a) :
    (g ◁ (λ_ (𝟙 a)).inv ≫ (α_ g (𝟙 a) (𝟙 a)).inv) ≫
      ((ρ_ g).hom ▷ 𝟙 a ≫ (ρ_ g).hom ≫ (λ_ g).inv) =
      (ρ_ g).hom ≫ (λ_ g).inv := by
  bicategory

private theorem adjunction_right_triangle_pre {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp (cellId G.loose) (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
          (Category.id_comp _) (Category.id_comp _)))
        (vcomp (associatorInv G.loose F.loose G.loose)
          (hcomp (vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
            (Category.id_comp _) (Category.id_comp _)) (cellId G.loose))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp (hcomp (cellId G.loose) (leftUnitorInv (looseId a)))
          (associatorInv G.loose (looseId a) (looseId a))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp (rightUnitor G.loose) (cellId (looseId a)))
          (hcomp G.counit G.unit) (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  -- Split both whiskered composites via interchange, pull the inverse associator past `F.unit`
  -- and `G.unit`, cancel `F.unit_vcomp_counit`, and slide `G.counit` past the right unitor.
  have hl : hcomp (cellId G.loose) (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (Category.id_comp _) (Category.id_comp _)) =
      vcomp (hcomp (cellId G.loose) (leftUnitorInv (looseId a)))
        (hcomp (cellId G.loose) (hcomp F.unit G.unit))
        (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _), PseudoDoubleCategory.id_vcomp]
  have hr : hcomp (vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
        (Category.id_comp _) (Category.id_comp _)) (cellId G.loose) =
      vcomp (hcomp (hcomp G.counit F.counit) (cellId G.loose))
        (hcomp (leftUnitor (looseId b)) (cellId G.loose))
        (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _), PseudoDoubleCategory.vcomp_id]
  rw [hl, hr]
  simp only [globular_vcomp_vcomp]
  rw [← globular_vcomp_vcomp (hcomp (cellId G.loose) (hcomp F.unit G.unit))
      (associatorInv G.loose F.loose G.loose),
    PseudoDoubleCategory.associatorInv_naturality (cellId G.loose) F.unit G.unit,
    globular_vcomp_vcomp,
    ← globular_vcomp_vcomp (hcomp (hcomp (cellId G.loose) F.unit) G.unit)
      (hcomp (hcomp G.counit F.counit) (cellId G.loose)),
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
      (Category.id_comp _), PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _), PseudoDoubleCategory.id_vcomp, F.unit_vcomp_counit,
    PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId b,
    ← PseudoDoubleCategory.interchange (hcomp G.counit (unitCell f))
      (rightUnitor (looseId b)) G.unit (cellId G.loose)
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.rightUnitor_naturality G.counit,
    ← PseudoDoubleCategory.interchange (rightUnitor G.loose) G.counit
      (cellId (looseId a)) G.unit
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp]

private theorem adjunction_right_triangle {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Bicategory.rightZigzag (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩)
        (f := F.loose) (g := G.loose)
        (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
          (Category.id_comp _) (Category.id_comp _)) =
      (Bicategory.rightUnitor (B := LooseBicat D) G.loose).hom ≫
        (Bicategory.leftUnitor (B := LooseBicat D) G.loose).inv := by
  rw [Bicategory.rightZigzag_eq]
  looseBicat_to_cell
  rw [adjunction_right_triangle_pre F G, G.hcomp_counit_unit]
  exact_looseBicat adjunction_right_triangle_bicat (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose

/-- A companion `F` and a conjoint `G` of the same tight arrow `f : a ⟶ b` form an adjunction
`F.loose ⊣ G.loose` in `LooseBicat D`. -/
def adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose G.loose where
  unit := vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
    (Category.id_comp _) (Category.id_comp _)
  counit := vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
    (Category.id_comp _) (Category.id_comp _)
  left_triangle := adjunction_left_triangle F G
  right_triangle := adjunction_right_triangle F G

/-- Unfolding formula for the unit of `Companion.adjunction`. -/
theorem adjunction_unit_def {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (F.adjunction G).unit =
      vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (Category.id_comp _) (Category.id_comp _) := (rfl)

/-- Unfolding formula for the counit of `Companion.adjunction`. -/
theorem adjunction_counit_def {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (F.adjunction G).counit =
      vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b))
        (Category.id_comp _) (Category.id_comp _) := (rfl)

/-- A companion of a tight arrow that also admits a conjoint is a left adjoint in
`LooseBicat D`. -/
theorem isLeftAdjoint {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Bicategory.IsLeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose :=
  Bicategory.IsLeftAdjoint.mk (F.adjunction G)

end Companion

/-- A conjoint of a tight arrow that also admits a companion is a right adjoint in
`LooseBicat D`. -/
theorem Conjoint.isRightAdjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) (F : Companion f) :
    Bicategory.IsRightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose :=
  Bicategory.IsRightAdjoint.mk (F.adjunction G)

namespace Companion

/-- The adjunction between `Companion.id` and `Conjoint.id` is the identity adjunction in
`LooseBicat D`. -/
@[simp]
theorem adjunction_id (a : D) :
    (Companion.id a).adjunction (Conjoint.id a) =
      Bicategory.Adjunction.id (B := LooseBicat D) ⟨a⟩ := by
  -- `Bicategory.Adjunction.id` has unit `(ρ_ (𝟙 ⟨a⟩)).inv` and counit `(ρ_ (𝟙 ⟨a⟩)).hom`,
  -- where `𝟙 ⟨a⟩` and `looseId a` are definitionally equal.
  ext
  · simp only [adjunction_unit_def, id_loose, Conjoint.id_loose, id_unit, Conjoint.id_unit,
      PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId]
    exact (LooseBicat.rightUnitor_inv (𝟙 (⟨a⟩ : LooseBicat D))).symm
  · simp only [adjunction_counit_def, id_loose, Conjoint.id_loose, Conjoint.id_counit, id_counit,
      PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId]
    exact (LooseBicat.rightUnitor_hom (𝟙 (⟨a⟩ : LooseBicat D))).symm

/-- Transporting both the companion and the conjoint along an equality of tight arrows preserves
the companion–conjoint adjunction. -/
@[simp]
theorem adjunction_cast {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Conjoint f) (h : f = g) :
    (F.cast h).adjunction (G.cast h) = F.adjunction G := by
  subst h
  ext <;> simp [adjunction_unit_def, adjunction_counit_def]

private theorem adjunction_comp_unit_mid {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (G₁ : Conjoint f) (F₂ : Companion g) (G₂ : Conjoint g) :
    hcomp (hcomp (cellId F₁.loose) F₂.unit) (hcomp G₂.unit (cellId G₁.loose)) =
      vcomp (associator F₁.loose (looseId b) (looseId b ⊙ G₁.loose))
        (vcomp (hcomp (cellId F₁.loose)
            (vcomp (associatorInv (looseId b) (looseId b) G₁.loose)
              (vcomp (hcomp (leftUnitor (looseId b)) (cellId G₁.loose))
                (vcomp (hcomp (F₂.adjunction G₂).unit (cellId G₁.loose))
                  (associator F₂.loose G₂.loose G₁.loose)
                  (Category.id_comp _) (Category.id_comp _))
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _)))
          (associatorInv F₁.loose F₂.loose (G₂.loose ⊙ G₁.loose))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  -- Rewrite `hcomp F₂.unit G₂.unit` via `(F₂.adjunction G₂).unit` and reassociate horizontally
  -- using associators so the middle term matches the bicategorical composite unit.
  have hunit : hcomp F₂.unit G₂.unit =
      vcomp (leftUnitor (looseId b)) (F₂.adjunction G₂).unit
        (Category.id_comp _) (Category.id_comp _) := by
    rw [adjunction_unit_def, ← vcomp_globular_vcomp,
      PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp]
  have hw : hcomp (vcomp (leftUnitor (looseId b)) (F₂.adjunction G₂).unit
        (Category.id_comp _) (Category.id_comp _)) (cellId G₁.loose) =
      vcomp (hcomp (leftUnitor (looseId b)) (cellId G₁.loose))
        (hcomp (F₂.adjunction G₂).unit (cellId G₁.loose))
        (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _),
      PseudoDoubleCategory.id_vcomp]
  rw [hcomp_hcomp_eq_associator_vcomp (cellId F₁.loose) F₂.unit (hcomp G₂.unit (cellId G₁.loose)),
    hcomp_hcomp_eq_associatorInv_vcomp F₂.unit G₂.unit (cellId G₁.loose),
    hunit, hw]
  simp only [← Globular.comp_def, ← Globular.whiskerLeft_def, Globular.whiskerLeft_comp]
  simp only [Globular.comp_def, Globular.whiskerLeft_def, vcomp_globular_vcomp]

private theorem adjunction_comp_unit_bicat {B : Type*} [Bicategory B] {a b c : B}
    {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (u₁ : 𝟙 a ⟶ f₁ ≫ g₁) (u₂ : 𝟙 b ⟶ f₂ ≫ g₂) :
    u₁ ≫ ((ρ_ f₁).inv ▷ g₁ ≫ (f₁ ≫ 𝟙 b) ◁ (λ_ g₁).inv) ≫
      (α_ f₁ (𝟙 b) (𝟙 b ≫ g₁)).hom ≫
      f₁ ◁ ((α_ (𝟙 b) (𝟙 b) g₁).inv ≫ (λ_ (𝟙 b)).hom ▷ g₁ ≫ u₂ ▷ g₁ ≫
        (α_ f₂ g₂ g₁).hom) ≫
      (α_ f₁ f₂ (g₂ ≫ g₁)).inv =
      u₁ ≫ (ρ_ f₁).inv ▷ g₁ ≫ (f₁ ◁ u₂) ▷ g₁ ≫ (α_ f₁ f₂ g₂).inv ▷ g₁ ≫
        (α_ (f₁ ≫ f₂) g₂ g₁).hom := by
  have hpre : ((ρ_ f₁).inv ▷ g₁ ≫ (f₁ ≫ 𝟙 b) ◁ (λ_ g₁).inv) ≫
      (α_ f₁ (𝟙 b) (𝟙 b ≫ g₁)).hom ≫
      f₁ ◁ ((α_ (𝟙 b) (𝟙 b) g₁).inv ≫ (λ_ (𝟙 b)).hom ▷ g₁) =
      (ρ_ f₁).inv ▷ g₁ ≫ (α_ f₁ (𝟙 b) g₁).hom := by bicategory
  have hpost : (α_ f₁ (𝟙 b) g₁).hom ≫ f₁ ◁ (u₂ ▷ g₁ ≫ (α_ f₂ g₂ g₁).hom) ≫
      (α_ f₁ f₂ (g₂ ≫ g₁)).inv =
      (f₁ ◁ u₂) ▷ g₁ ≫ (α_ f₁ f₂ g₂).inv ▷ g₁ ≫ (α_ (f₁ ≫ f₂) g₂ g₁).hom := by bicategory
  simp only [Category.assoc, Bicategory.whiskerLeft_comp] at hpre hpost ⊢
  rw [reassoc_of% hpre, hpost]

private theorem adjunction_comp_unit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (G₁ : Conjoint f) (F₂ : Companion g) (G₂ : Conjoint g) :
    ((F₁.comp F₂).adjunction (G₁.comp G₂)).unit =
      ((F₁.adjunction G₁).comp (F₂.adjunction G₂)).unit := by
  -- Expand both units, factor out `(F₁.adjunction G₁).unit` and `(F₂.adjunction G₂).unit` via
  -- interchange and `adjunction_comp_unit_mid`, then close by bicategorical coherence.
  rw [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit_eq, adjunction_unit_def]
  simp only [comp_loose, comp_unit, Conjoint.comp_loose, Conjoint.comp_unit]
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := rfl)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    globular_vcomp_vcomp (hcomp F₁.unit G₁.unit)
      (hcomp (rightUnitorInv F₁.loose) (leftUnitorInv G₁.loose)),
    ← globular_vcomp_vcomp (leftUnitorInv (looseId a)) (hcomp F₁.unit G₁.unit),
    ← adjunction_unit_def F₁ G₁,
    adjunction_comp_unit_mid F₁ G₁ F₂ G₂,
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := rightUnitorInv F₁.loose)
      (β := leftUnitorInv G₁.loose)]
  exact_looseBicat adjunction_comp_unit_bicat (F₁.adjunction G₁).unit (F₂.adjunction G₂).unit

private theorem adjunction_comp_counit_mid {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (G₁ : Conjoint f) (F₂ : Companion g) (G₂ : Conjoint g) :
    hcomp (hcomp (cellId G₂.loose) G₁.counit) (hcomp F₁.counit (cellId F₂.loose)) =
      vcomp (associator G₂.loose G₁.loose (F₁.loose ⊙ F₂.loose))
        (vcomp (hcomp (cellId G₂.loose)
            (vcomp (associatorInv G₁.loose F₁.loose F₂.loose)
              (vcomp (hcomp (F₁.adjunction G₁).counit (cellId F₂.loose))
                (vcomp (hcomp (leftUnitorInv (looseId b)) (cellId F₂.loose))
                  (associator (looseId b) (looseId b) F₂.loose)
                  (Category.id_comp _) (Category.id_comp _))
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _)))
          (associatorInv G₂.loose (looseId b) (looseId b ⊙ F₂.loose))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  -- Rewrite `hcomp G₁.counit F₁.counit` via `(F₁.adjunction G₁).counit` and reassociate
  -- horizontally so the middle term matches the bicategorical composite counit.
  have hcounit : hcomp G₁.counit F₁.counit =
      vcomp (F₁.adjunction G₁).counit (leftUnitorInv (looseId b))
        (Category.id_comp _) (Category.id_comp _) := by
    rw [adjunction_counit_def, vcomp_vcomp_globular,
      PseudoDoubleCategory.leftUnitor_vcomp_inv (looseId b), PseudoDoubleCategory.vcomp_id]
  have hw : hcomp (vcomp (F₁.adjunction G₁).counit (leftUnitorInv (looseId b))
        (Category.id_comp _) (Category.id_comp _)) (cellId F₂.loose) =
      vcomp (hcomp (F₁.adjunction G₁).counit (cellId F₂.loose))
        (hcomp (leftUnitorInv (looseId b)) (cellId F₂.loose))
        (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _),
      PseudoDoubleCategory.vcomp_id]
  rw [hcomp_hcomp_eq_associator_vcomp (cellId G₂.loose) G₁.counit
      (hcomp F₁.counit (cellId F₂.loose)),
    hcomp_hcomp_eq_associatorInv_vcomp G₁.counit F₁.counit (cellId F₂.loose),
    hcounit, hw]
  simp only [← Globular.comp_def, ← Globular.whiskerLeft_def, Globular.whiskerLeft_comp]
  simp only [Globular.comp_def, Globular.whiskerLeft_def, vcomp_globular_vcomp]

private theorem adjunction_comp_counit_bicat {B : Type*} [Bicategory B] {a' b' c' : B}
    {f₁ : a' ⟶ b'} {g₁ : b' ⟶ a'} {f₂ : b' ⟶ c'} {g₂ : c' ⟶ b'}
    (e₁ : g₁ ≫ f₁ ⟶ 𝟙 b') (e₂ : g₂ ≫ f₂ ⟶ 𝟙 c') :
    ((α_ g₂ g₁ (f₁ ≫ f₂)).hom ≫
      g₂ ◁ ((α_ g₁ f₁ f₂).inv ≫ e₁ ▷ f₂ ≫ (λ_ (𝟙 b')).inv ▷ f₂ ≫
        (α_ (𝟙 b') (𝟙 b') f₂).hom) ≫
      (α_ g₂ (𝟙 b') (𝟙 b' ≫ f₂)).inv) ≫
      ((ρ_ g₂).hom ▷ (𝟙 b' ≫ f₂) ≫ g₂ ◁ (λ_ f₂).hom) ≫ e₂ =
      (α_ (g₂ ≫ g₁) f₁ f₂).inv ≫ (α_ g₂ g₁ f₁).hom ▷ f₂ ≫ (g₂ ◁ e₁) ▷ f₂ ≫
        (ρ_ g₂).hom ▷ f₂ ≫ e₂ := by
  have hpre : (α_ g₂ g₁ (f₁ ≫ f₂)).hom ≫ g₂ ◁ ((α_ g₁ f₁ f₂).inv ≫ e₁ ▷ f₂) =
      (α_ (g₂ ≫ g₁) f₁ f₂).inv ≫ (α_ g₂ g₁ f₁).hom ▷ f₂ ≫ (g₂ ◁ e₁) ▷ f₂ ≫
        (α_ g₂ (𝟙 b') f₂).hom := by bicategory
  have hpost : (α_ g₂ (𝟙 b') f₂).hom ≫
      g₂ ◁ ((λ_ (𝟙 b')).inv ▷ f₂ ≫ (α_ (𝟙 b') (𝟙 b') f₂).hom) ≫
      (α_ g₂ (𝟙 b') (𝟙 b' ≫ f₂)).inv ≫ (ρ_ g₂).hom ▷ (𝟙 b' ≫ f₂) ≫ g₂ ◁ (λ_ f₂).hom =
      (ρ_ g₂).hom ▷ f₂ := by bicategory
  simp only [Category.assoc, Bicategory.whiskerLeft_comp] at hpre hpost ⊢
  rw [reassoc_of% hpre, reassoc_of% hpost]

private theorem adjunction_comp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (G₁ : Conjoint f) (F₂ : Companion g) (G₂ : Conjoint g) :
    ((F₁.comp F₂).adjunction (G₁.comp G₂)).counit =
      ((F₁.adjunction G₁).comp (F₂.adjunction G₂)).counit := by
  -- Expand both counits, factor out `(F₁.adjunction G₁).counit` and `(F₂.adjunction G₂).counit`
  -- via interchange and `adjunction_comp_counit_mid`, then close by bicategorical coherence.
  rw [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit_eq, adjunction_counit_def]
  simp only [comp_loose, comp_counit, Conjoint.comp_loose, Conjoint.comp_counit]
  rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := rfl)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.comp_id _),
    vcomp_vcomp_globular
      (vcomp (hcomp (hcomp (cellId G₂.loose) G₁.counit) (hcomp F₁.counit (cellId F₂.loose)))
        (hcomp (rightUnitor G₂.loose) (leftUnitor F₂.loose))
        (Category.comp_id _) (Category.comp_id _))
      (hcomp G₂.counit F₂.counit) (leftUnitor (looseId c))
      (Category.comp_id _) (Category.comp_id _),
    vcomp_vcomp_globular
      (hcomp (hcomp (cellId G₂.loose) G₁.counit) (hcomp F₁.counit (cellId F₂.loose)))
      (hcomp (rightUnitor G₂.loose) (leftUnitor F₂.loose)) _
      (Category.comp_id _) (Category.comp_id _),
    ← adjunction_counit_def F₂ G₂,
    adjunction_comp_counit_mid F₁ G₁ F₂ G₂,
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := rightUnitor G₂.loose)
      (β := leftUnitor F₂.loose)]
  exact_looseBicat adjunction_comp_counit_bicat (F₁.adjunction G₁).counit (F₂.adjunction G₂).counit

/-- The companion–conjoint adjunction of composite companions and conjoints is the composite
of their adjunctions in `LooseBicat D`. -/
@[simp]
theorem adjunction_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (G₁ : Conjoint f) (F₂ : Companion g) (G₂ : Conjoint g) :
    (F₁.comp F₂).adjunction (G₁.comp G₂) =
      (F₁.adjunction G₁).comp (F₂.adjunction G₂) := by
  ext
  · exact adjunction_comp_unit F₁ G₁ F₂ G₂
  · exact adjunction_comp_counit F₁ G₁ F₂ G₂

/-! ### Adjoint equivalence for companions of an isomorphism -/

/-- The unit of the companion–conjoint adjunction for `F : Companion e.hom` and
`F'.toConjointInv e.symm` equals the canonical companion comparison `(𝟙 a)_! ≅ F ⊙ F'`. -/
theorem adjunction_toConjointInv_unit {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (F.adjunction (F'.toConjointInv e.symm)).unit =
      (((Companion.id a).cast e.hom_inv_id.symm).uniqueUpToIso (F.comp F')).hom := by
  -- Use the universal property of `uniqueUpToIso`, peel the frame cast, split `F'.unit` via
  -- interchange, and slide `F.unit` past the right unitor.
  refine Companion.eq_uniqueUpToIso_hom_of_unit ((Companion.id a).cast e.hom_inv_id.symm)
    (F.comp F') _ ?_
  simp only [cast_loose, id_loose, comp_loose, toConjointInv_loose,
    cast_unit, id_unit, comp_unit, adjunction_unit_def, toConjointInv_unit,
    Iso.symm_hom, Iso.symm_inv]
  rw [PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.cast_vcomp (cellId (looseId a)) _
      (Category.id_comp _) (Category.id_comp _) rfl e.hom_inv_id.symm,
    PseudoDoubleCategory.id_vcomp]
  refine (Cell.cast_eq_iff _ _ rfl e.hom_inv_id.symm).mpr ?_
  have hswap : hcomp F.unit (vcomp (unitCell e.hom) F'.unit (Category.comp_id e.hom) e.hom_inv_id) =
      vcomp (hcomp F.unit (unitCell e.hom)) (hcomp (cellId F.loose) F'.unit)
        (Category.comp_id _) e.hom_inv_id := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.comp_id _)
        e.hom_inv_id,
      PseudoDoubleCategory.vcomp_id]
  rw [hswap, ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a))
      (hcomp F.unit (unitCell e.hom)) (hcomp (cellId F.loose) F'.unit)
      (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId a,
    ← PseudoDoubleCategory.rightUnitorInv_naturality F.unit,
    PseudoDoubleCategory.cast_vcomp]

/-- The counit of the companion–conjoint adjunction for `F : Companion e.hom` and
`F'.toConjointInv e.symm` equals the canonical companion comparison `F' ⊙ F ≅ (𝟙 b)_!`. -/
theorem adjunction_toConjointInv_counit {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (F.adjunction (F'.toConjointInv e.symm)).counit =
      ((F'.comp F).uniqueUpToIso ((Companion.id b).cast e.inv_hom_id.symm)).hom := by
  -- Use the universal property of `uniqueUpToIso`, peel the frame cast, split `F'.counit` via
  -- interchange, and slide `F.counit` past the left unitor.
  refine Companion.eq_uniqueUpToIso_hom_of_counit (F'.comp F)
    ((Companion.id b).cast e.inv_hom_id.symm) _ ?_
  simp only [cast_loose, id_loose, comp_loose, toConjointInv_loose,
    cast_counit, id_counit, comp_counit, adjunction_counit_def, toConjointInv_counit,
    Iso.symm_hom, Iso.symm_inv]
  rw [PseudoDoubleCategory.vcomp_cast_right,
    ← PseudoDoubleCategory.cast_vcomp _ (cellId (looseId b))
      (Category.comp_id _) (Category.comp_id _) e.inv_hom_id.symm rfl,
    PseudoDoubleCategory.vcomp_id]
  refine (Cell.cast_eq_iff _ _ e.inv_hom_id.symm rfl).mpr ?_
  have hswap : hcomp (vcomp F'.counit (unitCell e.hom) e.inv_hom_id (Category.id_comp e.hom))
        F.counit =
      vcomp (hcomp F'.counit (cellId F.loose)) (hcomp (unitCell e.hom) F.counit)
        e.inv_hom_id (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ e.inv_hom_id (Category.id_comp _)
        (Category.id_comp _),
      PseudoDoubleCategory.id_vcomp]
  rw [hswap, vcomp_vcomp_globular (hcomp F'.counit (cellId F.loose))
      (hcomp (unitCell e.hom) F.counit) (leftUnitor (looseId b))
      e.inv_hom_id (Category.id_comp _),
    PseudoDoubleCategory.leftUnitor_naturality F.counit,
    ← vcomp_globular_vcomp (hcomp F'.counit (cellId F.loose))
      (leftUnitor F.loose) F.counit e.inv_hom_id (Category.id_comp _),
    PseudoDoubleCategory.cast_vcomp]

/-- Companions of a tight isomorphism `e : a ≅ b` and its inverse `e.inv` form an adjoint
equivalence `⟨a⟩ ≌ ⟨b⟩` in `LooseBicat D`. -/
-- Body exposed so consumers can compute `hom`/`inv` from `(F.equivalence e F')`.
@[expose] def equivalence {a b : D} (e : a ≅ b) (F : Companion e.hom) (F' : Companion e.inv) :
    Bicategory.Equivalence (B := LooseBicat D) ⟨a⟩ ⟨b⟩ where
  hom := F.loose
  inv := F'.loose
  unit := (((Companion.id a).cast e.hom_inv_id.symm).uniqueUpToIso (F.comp F')).toIso
  counit := ((F'.comp F).uniqueUpToIso ((Companion.id b).cast e.inv_hom_id.symm)).toIso
  left_triangle := by
    apply Iso.ext
    have hu : (((Companion.id a).cast e.hom_inv_id.symm).uniqueUpToIso (F.comp F')).toIso.hom =
        (F.adjunction (F'.toConjointInv e.symm)).unit :=
      (GlobularIso.toIso_hom _).trans (adjunction_toConjointInv_unit e F F').symm
    have hc : ((F'.comp F).uniqueUpToIso ((Companion.id b).cast e.inv_hom_id.symm)).toIso.hom =
        (F.adjunction (F'.toConjointInv e.symm)).counit :=
      (GlobularIso.toIso_hom _).trans (adjunction_toConjointInv_counit e F F').symm
    have htri := (F.adjunction (F'.toConjointInv e.symm)).left_triangle
    refine Eq.trans ?_ htri
    exact congrArg₂ (Bicategory.leftZigzag (B := LooseBicat D) (f := F.loose) (g := F'.loose))
      hu hc

@[simp]
theorem equivalence_hom {a b : D} (e : a ≅ b) (F : Companion e.hom) (F' : Companion e.inv) :
    (F.equivalence e F').hom = F.loose := rfl

@[simp]
theorem equivalence_inv {a b : D} (e : a ≅ b) (F : Companion e.hom) (F' : Companion e.inv) :
    (F.equivalence e F').inv = F'.loose := rfl

@[simp]
theorem equivalence_unit {a b : D} (e : a ≅ b) (F : Companion e.hom) (F' : Companion e.inv) :
    (F.equivalence e F').unit =
      (((Companion.id a).cast e.hom_inv_id.symm).uniqueUpToIso (F.comp F')).toIso := (rfl)

@[simp]
theorem equivalence_counit {a b : D} (e : a ≅ b) (F : Companion e.hom) (F' : Companion e.inv) :
    (F.equivalence e F').counit =
      ((F'.comp F).uniqueUpToIso ((Companion.id b).cast e.inv_hom_id.symm)).toIso := (rfl)

/-- The adjunction underlying `F.equivalence e F'` is `F.adjunction (F'.toConjointInv e.symm)`. -/
@[simp]
theorem equivalence_adj {a b : D} (e : a ≅ b) (F : Companion e.hom) (F' : Companion e.inv) :
    (F.equivalence e F').adj = F.adjunction (F'.toConjointInv e.symm) := by
  ext
  · exact (GlobularIso.toIso_hom _).trans (adjunction_toConjointInv_unit e F F').symm
  · exact (GlobularIso.toIso_hom _).trans (adjunction_toConjointInv_counit e F F').symm

end Companion

end

end TauCeti
