/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The tight 2-category of a pseudo double category

Given a pseudo double category `D`, its tight objects and tight arrows form a strict bicategory
(strict 2-category) `TauCeti.TightBicat D`, whose 2-morphisms `f ⟶ g` between tight arrows
`f g : a ⟶ b` are cells `Cell (looseId a) (looseId b) g f`.

This orientation matches both vertical pasting of cells between loose identities (with `β` on the
left and `α` on the right in `hcomp β α` so the middle frame `g` agrees) and the framed cell
calculus of proarrow equipments, where a cell `Cell U_a U_b g f` corresponds to a 2-cell
`f ⟶ g` in the tight 2-category.

## Main declarations

* `TauCeti.TightBicat` and `TauCeti.TightBicat.Hom`: the object and 1-morphism wrappers for the
  tight 2-category of `D`.
* `TauCeti.TightBicat.instBicategory` and `TauCeti.TightBicat.instStrict`: the strict bicategory
  structure on `TightBicat D`.
* `TauCeti.TightBicat.whiskerRight_comp_whiskerLeft` and
  `TauCeti.TightBicat.whiskerLeft_comp_whiskerRight`: identification of horizontal composition of
  2-cells with `vcomp`.
* `TauCeti.TightBicat.isLocallyDiscrete_iff_full_unit`: `TightBicat D` is locally discrete iff
  `PseudoDoubleCategory.unit D : D ⥤ LooseArrow D` is full.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2 and
  Appendix C.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct Bicategory

/-- The objects of a pseudo double category `D`, equipped with tight morphisms as 1-morphisms
and cells between loose identities as 2-morphisms. -/
@[ext]
structure TightBicat (D : Type u) : Type u where
  /-- The underlying object of the double category. -/
  obj : D

namespace TightBicat

section CategoryStruct

variable {D : Type u} [Category.{v} D]

/-- A 1-morphism in `TightBicat D` is a tight morphism in `D`, wrapped to avoid a `Category`
diamond on `a.obj ⟶ b.obj`. -/
@[ext]
structure Hom (a b : TightBicat D) : Type v where
  /-- The underlying tight morphism in `D`. -/
  hom : a.obj ⟶ b.obj

instance categoryStruct : CategoryStruct.{v} (TightBicat D) where
  Hom := Hom
  id a := ⟨𝟙 a.obj⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

@[ext]
theorem hom_ext {a b : TightBicat D} {f g : a ⟶ b} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem id_hom (a : TightBicat D) : (𝟙 a : a ⟶ a).hom = 𝟙 a.obj := (rfl)

@[simp]
theorem comp_hom {a b c : TightBicat D} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).hom = f.hom ≫ g.hom := (rfl)

end CategoryStruct

section Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem leftUnitorInv_vcomp_hcomp_leftUnitorInv_associator (a : D) :
    vcomp
        (vcomp (leftUnitorInv (looseId a))
          (hcomp (leftUnitorInv (looseId a)) (cellId (looseId a)))
          (Category.id_comp _) (Category.id_comp _))
        (associator (looseId a) (looseId a) (looseId a))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (leftUnitorInv (looseId a))
        (hcomp (cellId (looseId a)) (leftUnitorInv (looseId a)))
        (Category.id_comp _) (Category.id_comp _) := by
  have h :
      (Bicategory.leftUnitor (𝟙 (⟨a⟩ : LooseBicat D))).inv ≫
          ((Bicategory.leftUnitor (𝟙 (⟨a⟩ : LooseBicat D))).inv ▷ 𝟙 (⟨a⟩ : LooseBicat D)) ≫
          (Bicategory.associator (𝟙 (⟨a⟩ : LooseBicat D))
            (𝟙 (⟨a⟩ : LooseBicat D)) (𝟙 (⟨a⟩ : LooseBicat D))).hom =
        (Bicategory.leftUnitor (𝟙 (⟨a⟩ : LooseBicat D))).inv ≫
          (𝟙 (⟨a⟩ : LooseBicat D) ◁ (Bicategory.leftUnitor (𝟙 (⟨a⟩ : LooseBicat D))).inv) := by
    bicategory
  -- Normalize the bicategory's induced hom-category and 1-cell operations to globular cell ops.
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at h
  rw [PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 a)]
  simpa only [LooseBicat.leftUnitor_inv, LooseBicat.associator_hom, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.comp_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def] using h

private theorem associator_vcomp_hcomp_leftUnitor_vcomp_leftUnitor (a : D) :
    vcomp (associator (looseId a) (looseId a) (looseId a))
        (vcomp (hcomp (cellId (looseId a)) (leftUnitor (looseId a))) (leftUnitor (looseId a))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (leftUnitor (looseId a)) (cellId (looseId a))) (leftUnitor (looseId a))
        (Category.id_comp _) (Category.id_comp _) := by
  have h :
      (Bicategory.associator (𝟙 (⟨a⟩ : LooseBicat D))
          (𝟙 (⟨a⟩ : LooseBicat D)) (𝟙 (⟨a⟩ : LooseBicat D))).hom ≫
          (𝟙 (⟨a⟩ : LooseBicat D) ◁ (Bicategory.leftUnitor (𝟙 (⟨a⟩ : LooseBicat D))).hom) ≫
          (Bicategory.leftUnitor (𝟙 (⟨a⟩ : LooseBicat D))).hom =
        ((Bicategory.leftUnitor (𝟙 (⟨a⟩ : LooseBicat D))).hom ▷ 𝟙 (⟨a⟩ : LooseBicat D)) ≫
          (Bicategory.leftUnitor (𝟙 (⟨a⟩ : LooseBicat D))).hom := by
    bicategory
  -- Normalize the bicategory's induced hom-category and 1-cell operations to globular cell ops.
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at h
  simpa only [LooseBicat.leftUnitor_hom, LooseBicat.associator_hom, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.comp_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def] using h

private theorem hcomp_comp₂_right {a b : D} {f g h k : a ⟶ b}
    (α : Cell (looseId a) (looseId b) g f) (β : Cell (looseId a) (looseId b) h g)
    (γ : Cell (looseId a) (looseId b) k h) :
    hcomp γ
        (vcomp
          (vcomp (leftUnitorInv (looseId a)) (hcomp β α)
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _)) =
      vcomp
        (vcomp (hcomp (cellId (looseId a)) (leftUnitorInv (looseId a))) (hcomp γ (hcomp β α))
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId (looseId b)) (leftUnitor (looseId b)))
        (Category.comp_id _) (Category.comp_id _) := by
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp γ, ← PseudoDoubleCategory.vcomp_id
    (vcomp (cellId (looseId a)) γ (Category.id_comp _) (Category.id_comp _))]
  simp only [PseudoDoubleCategory.interchange]

private theorem hcomp_comp₂_left {a b : D} {f g h k : a ⟶ b}
    (α : Cell (looseId a) (looseId b) g f) (β : Cell (looseId a) (looseId b) h g)
    (γ : Cell (looseId a) (looseId b) k h) :
    hcomp
        (vcomp
          (vcomp (leftUnitorInv (looseId a)) (hcomp γ β)
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _))
        α =
      vcomp
        (vcomp (hcomp (leftUnitorInv (looseId a)) (cellId (looseId a))) (hcomp (hcomp γ β) α)
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (leftUnitor (looseId b)) (cellId (looseId b)))
        (Category.comp_id _) (Category.comp_id _) := by
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp α, ← PseudoDoubleCategory.vcomp_id
    (vcomp (cellId (looseId a)) α (Category.id_comp _) (Category.id_comp _))]
  simp only [PseudoDoubleCategory.interchange]

private theorem comp₂_assoc_lhs {a b : D} {f g h k : a ⟶ b}
    (α : Cell (looseId a) (looseId b) g f) (β : Cell (looseId a) (looseId b) h g)
    (γ : Cell (looseId a) (looseId b) k h) :
    vcomp
        (vcomp (leftUnitorInv (looseId a))
          (vcomp
            (vcomp (hcomp (cellId (looseId a)) (leftUnitorInv (looseId a)))
              (hcomp γ (hcomp β α)) (Category.id_comp _) (Category.id_comp _))
            (hcomp (cellId (looseId b)) (leftUnitor (looseId b)))
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (leftUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _) =
      vcomp
        (vcomp (leftUnitorInv (looseId a))
          (hcomp (leftUnitorInv (looseId a)) (cellId (looseId a)))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp
          (vcomp (associator (looseId a) (looseId a) (looseId a)) (hcomp γ (hcomp β α))
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (cellId (looseId b)) (leftUnitor (looseId b))) (leftUnitor (looseId b))
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [PseudoDoubleCategory.vcomp_assoc (f₁₂ := k) (g₁₂ := f) (f₂₃ := k) (g₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := k) (g₁₂ := f) (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := k) (g₁₂ := f) (f₂₃ := k) (g₂₃ := f),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (f₂₃ := k) (g₂₃ := f),
    ← leftUnitorInv_vcomp_hcomp_leftUnitorInv_associator a,
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (f₂₃ := k) (g₂₃ := f),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := k) (g₁₂ := f) (f₂₃ := k) (g₂₃ := f)
      (associator (looseId a) (looseId a) (looseId a))]

private theorem comp₂_assoc_rhs {a b : D} {f g h k : a ⟶ b}
    (α : Cell (looseId a) (looseId b) g f) (β : Cell (looseId a) (looseId b) h g)
    (γ : Cell (looseId a) (looseId b) k h) :
    vcomp
        (vcomp (leftUnitorInv (looseId a))
          (hcomp (leftUnitorInv (looseId a)) (cellId (looseId a)))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp
          (vcomp (associator (looseId a) (looseId a) (looseId a)) (hcomp γ (hcomp β α))
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (cellId (looseId b)) (leftUnitor (looseId b))) (leftUnitor (looseId b))
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp
        (vcomp (leftUnitorInv (looseId a))
          (vcomp
            (vcomp (hcomp (leftUnitorInv (looseId a)) (cellId (looseId a)))
              (hcomp (hcomp γ β) α) (Category.id_comp _) (Category.id_comp _))
            (hcomp (leftUnitor (looseId b)) (cellId (looseId b)))
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (leftUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _) := by
  rw [← PseudoDoubleCategory.associator_naturality γ β α,
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := k) (g₁₂ := f) (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 b),
    associator_vcomp_hcomp_leftUnitor_vcomp_leftUnitor b,
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (f₂₃ := k) (g₂₃ := f),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := k) (g₁₂ := f) (f₂₃ := k) (g₂₃ := f),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := k) (g₁₂ := f) (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := k) (g₁₂ := f) (f₂₃ := k) (g₂₃ := f)]

private theorem comp₂_assoc_aux {a b : D} {f g h k : a ⟶ b}
    (α : Cell (looseId a) (looseId b) g f) (β : Cell (looseId a) (looseId b) h g)
    (γ : Cell (looseId a) (looseId b) k h) :
    vcomp
        (vcomp (leftUnitorInv (looseId a))
          (hcomp γ
            (vcomp
              (vcomp (leftUnitorInv (looseId a)) (hcomp β α)
                (Category.id_comp _) (Category.id_comp _))
              (leftUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _)))
          (Category.id_comp _) (Category.id_comp _))
        (leftUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _) =
      vcomp
        (vcomp (leftUnitorInv (looseId a))
          (hcomp
            (vcomp
              (vcomp (leftUnitorInv (looseId a)) (hcomp γ β)
                (Category.id_comp _) (Category.id_comp _))
              (leftUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _))
            α)
          (Category.id_comp _) (Category.id_comp _))
        (leftUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _) := by
  rw [hcomp_comp₂_right, hcomp_comp₂_left]
  exact (comp₂_assoc_lhs α β γ).trans (comp₂_assoc_rhs α β γ)

/-- The hom-categories of `TightBicat D`, with 2-morphisms `f ⟶ g` given by cells
`Cell (looseId a.obj) (looseId b.obj) g.hom f.hom`. -/
instance homCategory (a b : TightBicat D) : Category.{x} (a ⟶ b) where
  Hom f g := Cell (looseId a.obj) (looseId b.obj) g.hom f.hom
  id f := unitCell f.hom
  comp α β :=
    vcomp
      (vcomp (leftUnitorInv (looseId a.obj)) (hcomp β α) (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (looseId b.obj)) (Category.comp_id _) (Category.comp_id _)
  id_comp β := by
    rw [PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
      PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId]
    exact PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor β
  comp_id α := PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor α
  assoc α β γ := by exact comp₂_assoc_aux α β γ

theorem id₂_def {a b : TightBicat D} (f : a ⟶ b) : (𝟙 f : f ⟶ f) = unitCell f.hom := (rfl)

theorem comp₂_def {a b : TightBicat D} {f g h : a ⟶ b} (α : f ⟶ g) (β : g ⟶ h) :
    α ≫ β =
      vcomp
        (vcomp (leftUnitorInv (looseId a.obj)) (hcomp β α)
          (Category.id_comp _) (Category.id_comp _))
        (leftUnitor (looseId b.obj)) (Category.comp_id _) (Category.comp_id _) :=
  (rfl)

@[simp]
theorem eqToHom_comp_eq_cast {a b : TightBicat D} {f g h : a ⟶ b} (he : f = g) (α : g ⟶ h) :
    eqToHom he ≫ α = α.cast rfl (congrArg Hom.hom he.symm) := by
  cases he
  simp only [eqToHom_refl, Category.id_comp, Cell.cast_rfl]

@[simp]
theorem comp_eqToHom_eq_cast {a b : TightBicat D} {f g h : a ⟶ b} (α : f ⟶ g) (he : g = h) :
    α ≫ eqToHom he = α.cast (congrArg Hom.hom he) rfl := by
  cases he
  simp only [eqToHom_refl, Category.comp_id, Cell.cast_rfl]

theorem eqToHom_eq_cast_unitCell {a b : TightBicat D} {f g : a ⟶ b} (he : f = g) :
    (eqToHom he : f ⟶ g) = (unitCell f.hom).cast (congrArg Hom.hom he) rfl := by
  cases he
  simp only [eqToHom_refl, id₂_def, Cell.cast_rfl]

private theorem whiskerLeft_comp_aux {a b c : TightBicat D} (p : a ⟶ b) {f g h : b ⟶ c}
    (α : f ⟶ g) (β : g ⟶ h) :
    ((vcomp (unitCell p.hom) α rfl rfl : p ≫ f ⟶ p ≫ g) ≫
        (vcomp (unitCell p.hom) β rfl rfl : p ≫ g ⟶ p ≫ h) : p ≫ f ⟶ p ≫ h) =
      vcomp (unitCell p.hom) (α ≫ β) rfl rfl := by
  simp only [comp₂_def]
  rw [PseudoDoubleCategory.interchange, PseudoDoubleCategory.hcomp_unitCell_self p.hom,
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := p.hom ≫ h.hom) (g₁₂ := p.hom ≫ f.hom)
      (f₂₃ := p.hom ≫ h.hom) (g₂₃ := p.hom ≫ f.hom),
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := p.hom ≫ h.hom) (g₁₂ := p.hom ≫ f.hom)
      (f₂₃ := h.hom) (g₂₃ := f.hom),
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := p.hom) (g₁₂ := p.hom)
      (f₂₃ := h.hom) (g₂₃ := f.hom),
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := p.hom) (g₁₂ := p.hom)
      (f₂₃ := p.hom ≫ h.hom) (g₂₃ := p.hom ≫ f.hom),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a.obj) (g₁₂ := 𝟙 a.obj)
      (f₂₃ := p.hom ≫ h.hom) (g₂₃ := p.hom ≫ f.hom)]
  simp only [PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp]
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := h.hom) (g₁₂ := f.hom)
    (f₂₃ := h.hom) (g₂₃ := f.hom) (leftUnitorInv (looseId b.obj))]

private theorem whiskerRight_comp_aux {a b c : TightBicat D} {f g h : a ⟶ b}
    (α : f ⟶ g) (β : g ⟶ h) (q : b ⟶ c) :
    ((vcomp α (unitCell q.hom) rfl rfl : f ≫ q ⟶ g ≫ q) ≫
        (vcomp β (unitCell q.hom) rfl rfl : g ≫ q ⟶ h ≫ q) : f ≫ q ⟶ h ≫ q) =
      vcomp (α ≫ β) (unitCell q.hom) rfl rfl := by
  simp only [comp₂_def]
  rw [PseudoDoubleCategory.interchange, PseudoDoubleCategory.hcomp_unitCell_self q.hom,
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := h.hom ≫ q.hom) (g₁₂ := f.hom ≫ q.hom)
      (f₂₃ := h.hom ≫ q.hom) (g₂₃ := f.hom ≫ q.hom),
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := h.hom ≫ q.hom) (g₁₂ := f.hom ≫ q.hom)
      (f₂₃ := q.hom) (g₂₃ := q.hom),
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := q.hom) (g₁₂ := q.hom)
      (f₂₃ := 𝟙 c.obj) (g₂₃ := 𝟙 c.obj)]
  simp only [PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := h.hom) (g₁₂ := f.hom)
      (f₂₃ := q.hom) (g₂₃ := q.hom),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := h.hom) (g₁₂ := f.hom)
      (f₂₃ := h.hom ≫ q.hom) (g₂₃ := f.hom ≫ q.hom),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := h.hom) (g₁₂ := f.hom)
      (f₂₃ := h.hom) (g₂₃ := f.hom)]

private theorem id_whiskerLeft_aux {a b : TightBicat D} {f g : a ⟶ b} (α : f ⟶ g) :
    eqToHom (hom_ext (Category.id_comp f.hom)) ≫ α ≫
        eqToHom (hom_ext (Category.id_comp g.hom)).symm =
      vcomp (unitCell (𝟙 a : a ⟶ a).hom) α rfl rfl := by
  rw [eqToHom_comp_eq_cast, comp_eqToHom_eq_cast, Cell.cast_cast, Cell.cast_eq_iff,
    PseudoDoubleCategory.cast_vcomp]
  have h := (PseudoDoubleCategory.id_vcomp α).symm
  rw [← PseudoDoubleCategory.unitCell_id a.obj] at h
  exact h

private theorem comp_whiskerLeft_aux {a b c d : TightBicat D} (p : a ⟶ b) (q : b ⟶ c)
    {r₁ r₂ : c ⟶ d} (α : r₁ ⟶ r₂) :
    eqToHom (hom_ext (Category.assoc p.hom q.hom r₁.hom)) ≫
        (vcomp (unitCell p.hom) (vcomp (unitCell q.hom) α rfl rfl) rfl rfl :
          p ≫ q ≫ r₁ ⟶ p ≫ q ≫ r₂) ≫
        eqToHom (hom_ext (Category.assoc p.hom q.hom r₂.hom)).symm =
      vcomp (unitCell (p ≫ q).hom) α rfl rfl := by
  rw [eqToHom_comp_eq_cast, comp_eqToHom_eq_cast, Cell.cast_cast, Cell.cast_eq_iff,
    PseudoDoubleCategory.cast_vcomp]
  have h := (PseudoDoubleCategory.vcomp_assoc (unitCell p.hom) (unitCell q.hom) α
    rfl rfl rfl rfl (Category.assoc p.hom q.hom r₂.hom) (Category.assoc p.hom q.hom r₁.hom)
    rfl rfl).symm
  rw [PseudoDoubleCategory.unitCell_comp p.hom q.hom rfl] at h
  exact h

private theorem whiskerRight_id_aux {a b : TightBicat D} {f g : a ⟶ b} (α : f ⟶ g) :
    eqToHom (hom_ext (Category.comp_id f.hom)) ≫ α ≫
        eqToHom (hom_ext (Category.comp_id g.hom)).symm =
      vcomp α (unitCell (𝟙 b : b ⟶ b).hom) rfl rfl := by
  rw [eqToHom_comp_eq_cast, comp_eqToHom_eq_cast, Cell.cast_cast, Cell.cast_eq_iff,
    PseudoDoubleCategory.cast_vcomp]
  have h := (PseudoDoubleCategory.vcomp_id α).symm
  rw [← PseudoDoubleCategory.unitCell_id b.obj] at h
  exact h

private theorem whiskerRight_comp_assoc_aux {a b c d : TightBicat D} {f₁ f₂ : a ⟶ b}
    (α : f₁ ⟶ f₂) (q : b ⟶ c) (r : c ⟶ d) :
    eqToHom (hom_ext (Category.assoc f₁.hom q.hom r.hom)).symm ≫
        (vcomp (vcomp α (unitCell q.hom) rfl rfl) (unitCell r.hom) rfl rfl :
          (f₁ ≫ q) ≫ r ⟶ (f₂ ≫ q) ≫ r) ≫
        eqToHom (hom_ext (Category.assoc f₂.hom q.hom r.hom)) =
      vcomp α (unitCell (q ≫ r).hom) rfl rfl := by
  rw [eqToHom_comp_eq_cast, comp_eqToHom_eq_cast, Cell.cast_cast, Cell.cast_eq_iff,
    PseudoDoubleCategory.cast_vcomp]
  have h := PseudoDoubleCategory.vcomp_assoc α (unitCell q.hom) (unitCell r.hom)
    rfl rfl rfl rfl rfl rfl (Category.assoc f₂.hom q.hom r.hom).symm
    (Category.assoc f₁.hom q.hom r.hom).symm
  rw [PseudoDoubleCategory.unitCell_comp q.hom r.hom rfl] at h
  exact h

private theorem whisker_assoc_aux {a b c d : TightBicat D} (p : a ⟶ b) {q₁ q₂ : b ⟶ c}
    (α : q₁ ⟶ q₂) (r : c ⟶ d) :
    eqToHom (hom_ext (Category.assoc p.hom q₁.hom r.hom)) ≫
        (vcomp (unitCell p.hom) (vcomp α (unitCell r.hom) rfl rfl) rfl rfl :
          p ≫ q₁ ≫ r ⟶ p ≫ q₂ ≫ r) ≫
        eqToHom (hom_ext (Category.assoc p.hom q₂.hom r.hom)).symm =
      vcomp (vcomp (unitCell p.hom) α rfl rfl) (unitCell r.hom) rfl rfl := by
  rw [eqToHom_comp_eq_cast, comp_eqToHom_eq_cast, Cell.cast_cast, Cell.cast_eq_iff]
  simpa only [PseudoDoubleCategory.cast_vcomp] using
    (PseudoDoubleCategory.vcomp_assoc (unitCell p.hom) α (unitCell r.hom) _ _ _ _ _ _ _ _).symm

private theorem vcomp_eqToHom_unitCell {a b c : TightBicat D} {f₁ f₂ : a ⟶ b} (he : f₁ = f₂)
    (g : b ⟶ c) :
    (vcomp (eqToHom he) (unitCell g.hom) rfl rfl : f₁ ≫ g ⟶ f₂ ≫ g) =
      eqToHom (congrArg (· ≫ g) he) := by
  cases he
  simp only [eqToHom_refl, id₂_def, PseudoDoubleCategory.unitCell_comp]

private theorem vcomp_unitCell_eqToHom {a b c : TightBicat D} (f : a ⟶ b) {g₁ g₂ : b ⟶ c}
    (he : g₁ = g₂) :
    (vcomp (unitCell f.hom) (eqToHom he) rfl rfl : f ≫ g₁ ⟶ f ≫ g₂) =
      eqToHom (congrArg (f ≫ ·) he) := by
  cases he
  simp only [eqToHom_refl, id₂_def, PseudoDoubleCategory.unitCell_comp]

private theorem pentagon_aux {a b c d e : TightBicat D}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : d ⟶ e) :
    (vcomp (eqToHom (hom_ext (Category.assoc f.hom g.hom h.hom)) :
          (f ≫ g) ≫ h ⟶ f ≫ g ≫ h) (unitCell k.hom) rfl rfl :
          ((f ≫ g) ≫ h) ≫ k ⟶ (f ≫ g ≫ h) ≫ k) ≫
        eqToHom (hom_ext (Category.assoc f.hom (g.hom ≫ h.hom) k.hom)) ≫
        (vcomp (unitCell f.hom)
          (eqToHom (hom_ext (Category.assoc g.hom h.hom k.hom)) : (g ≫ h) ≫ k ⟶ g ≫ h ≫ k)
          rfl rfl : f ≫ (g ≫ h) ≫ k ⟶ f ≫ g ≫ h ≫ k) =
      eqToHom (hom_ext (Category.assoc (f.hom ≫ g.hom) h.hom k.hom)) ≫
        eqToHom (hom_ext (Category.assoc f.hom g.hom (h.hom ≫ k.hom))) := by
  rw [vcomp_eqToHom_unitCell, vcomp_unitCell_eqToHom, eqToHom_trans, eqToHom_trans, eqToHom_trans]

private theorem triangle_aux {a b c : TightBicat D} (f : a ⟶ b) (g : b ⟶ c) :
    eqToHom (hom_ext (Category.assoc f.hom (𝟙 b.obj) g.hom)) ≫
        (vcomp (unitCell f.hom)
          (eqToHom (hom_ext (Category.id_comp g.hom)) : 𝟙 b ≫ g ⟶ g) rfl rfl :
          f ≫ 𝟙 b ≫ g ⟶ f ≫ g) =
      (vcomp (eqToHom (hom_ext (Category.comp_id f.hom)) : f ≫ 𝟙 b ⟶ f)
        (unitCell g.hom) rfl rfl : (f ≫ 𝟙 b) ≫ g ⟶ f ≫ g) := by
  rw [vcomp_unitCell_eqToHom, vcomp_eqToHom_unitCell, eqToHom_trans]

private theorem whiskerRight_comp_whiskerLeft_aux {a b c : TightBicat D}
    {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ c} (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) :
    ((vcomp α (unitCell g₁.hom) rfl rfl : f₁ ≫ g₁ ⟶ f₂ ≫ g₁) ≫
        (vcomp (unitCell f₂.hom) β rfl rfl : f₂ ≫ g₁ ⟶ f₂ ≫ g₂) : f₁ ≫ g₁ ⟶ f₂ ≫ g₂) =
      vcomp α β rfl rfl := by
  simp only [comp₂_def]
  rw [PseudoDoubleCategory.interchange,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f₂.hom) (g₁₂ := f₁.hom)
      (f₂₃ := f₂.hom ≫ g₂.hom) (g₂₃ := f₁.hom ≫ g₁.hom),
    ← PseudoDoubleCategory.leftUnitorInv_naturality α,
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := f₂.hom) (g₁₂ := f₁.hom)
      (f₂₃ := g₂.hom) (g₂₃ := g₁.hom),
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := f₂.hom ≫ g₂.hom) (g₁₂ := f₁.hom ≫ g₁.hom)
      (f₂₃ := g₂.hom) (g₂₃ := g₁.hom),
    PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId,
    PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor β]

private theorem whiskerLeft_comp_whiskerRight_aux {a b c : TightBicat D}
    {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ c} (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) :
    ((vcomp (unitCell f₁.hom) β rfl rfl : f₁ ≫ g₁ ⟶ f₁ ≫ g₂) ≫
        (vcomp α (unitCell g₂.hom) rfl rfl : f₁ ≫ g₂ ⟶ f₂ ≫ g₂) : f₁ ≫ g₁ ⟶ f₂ ≫ g₂) =
      vcomp α β rfl rfl := by
  simp only [comp₂_def]
  rw [PseudoDoubleCategory.interchange,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f₂.hom) (g₁₂ := f₁.hom)
      (f₂₃ := f₂.hom ≫ g₂.hom) (g₂₃ := f₁.hom ≫ g₁.hom),
    PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId a.obj,
    ← PseudoDoubleCategory.rightUnitorInv_naturality α,
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := f₂.hom) (g₁₂ := f₁.hom)
      (f₂₃ := g₂.hom) (g₂₃ := g₁.hom),
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := f₂.hom ≫ g₂.hom) (g₁₂ := f₁.hom ≫ g₁.hom)
      (f₂₃ := g₂.hom) (g₂₃ := g₁.hom),
    ← PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId b.obj,
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor β]

/-- The strict bicategory structure on `TightBicat D`. -/
instance instBicategory : Bicategory.{x, v} (TightBicat D) where
  toCategoryStruct := categoryStruct
  homCategory := homCategory
  whiskerLeft p _ _ α := vcomp (unitCell p.hom) α rfl rfl
  whiskerRight α q := vcomp α (unitCell q.hom) rfl rfl
  associator f g h := eqToIso (hom_ext (Category.assoc f.hom g.hom h.hom))
  leftUnitor f := eqToIso (hom_ext (Category.id_comp f.hom))
  rightUnitor f := eqToIso (hom_ext (Category.comp_id f.hom))
  whiskerLeft_id p f := PseudoDoubleCategory.unitCell_comp p.hom f.hom rfl
  whiskerLeft_comp := by intros; exact (whiskerLeft_comp_aux _ _ _).symm
  id_whiskerLeft := by intros; exact (id_whiskerLeft_aux _).symm
  comp_whiskerLeft := by intros; exact (comp_whiskerLeft_aux _ _ _).symm
  id_whiskerRight p q := PseudoDoubleCategory.unitCell_comp p.hom q.hom rfl
  comp_whiskerRight := by intros; exact (whiskerRight_comp_aux _ _ _).symm
  whiskerRight_id := by intros; exact (whiskerRight_id_aux _).symm
  whiskerRight_comp := by intros; exact (whiskerRight_comp_assoc_aux _ _ _).symm
  whisker_assoc := by intros; exact (whisker_assoc_aux _ _ _).symm
  whisker_exchange := by
    intros; exact (whiskerLeft_comp_whiskerRight_aux _ _).trans
      (whiskerRight_comp_whiskerLeft_aux _ _).symm
  pentagon := by intros; exact pentagon_aux _ _ _ _
  triangle := by intros; exact triangle_aux _ _

/-- `TightBicat D` is a strict bicategory. -/
instance instStrict : Bicategory.Strict (TightBicat D) where
  id_comp f := hom_ext (Category.id_comp f.hom)
  comp_id f := hom_ext (Category.comp_id f.hom)
  assoc f g h := hom_ext (Category.assoc f.hom g.hom h.hom)

theorem whiskerLeft_def {a b c : TightBicat D} (p : a ⟶ b) {f g : b ⟶ c} (α : f ⟶ g) :
    p ◁ α = vcomp (unitCell p.hom) α rfl rfl := (rfl)

theorem whiskerRight_def {a b c : TightBicat D} {f g : a ⟶ b} (α : f ⟶ g) (q : b ⟶ c) :
    α ▷ q = vcomp α (unitCell q.hom) rfl rfl := (rfl)

/-- Horizontal composition of a right-whiskered 2-cell and a left-whiskered 2-cell in
`TightBicat D` equals `vcomp`. -/
@[simp]
theorem whiskerRight_comp_whiskerLeft {a b c : TightBicat D} {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ c}
    (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) :
    (α ▷ g₁) ≫ (f₂ ◁ β) = vcomp α β rfl rfl :=
  whiskerRight_comp_whiskerLeft_aux α β

/-- Horizontal composition of a left-whiskered 2-cell and a right-whiskered 2-cell in
`TightBicat D` equals `vcomp`. -/
@[simp]
theorem whiskerLeft_comp_whiskerRight {a b c : TightBicat D} {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ c}
    (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) :
    (f₁ ◁ β) ≫ (α ▷ g₂) = vcomp α β rfl rfl :=
  whiskerLeft_comp_whiskerRight_aux α β

@[simp]
theorem leftUnitor_hom {a b : TightBicat D} (f : a ⟶ b) :
    (Bicategory.leftUnitor f).hom = eqToHom (Bicategory.Strict.id_comp f) := (rfl)

@[simp]
theorem leftUnitor_inv {a b : TightBicat D} (f : a ⟶ b) :
    (Bicategory.leftUnitor f).inv = eqToHom (Bicategory.Strict.id_comp f).symm := (rfl)

@[simp]
theorem rightUnitor_hom {a b : TightBicat D} (f : a ⟶ b) :
    (Bicategory.rightUnitor f).hom = eqToHom (Bicategory.Strict.comp_id f) := (rfl)

@[simp]
theorem rightUnitor_inv {a b : TightBicat D} (f : a ⟶ b) :
    (Bicategory.rightUnitor f).inv = eqToHom (Bicategory.Strict.comp_id f).symm := (rfl)

@[simp]
theorem associator_hom {a b c d : TightBicat D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (Bicategory.associator f g h).hom = eqToHom (Bicategory.Strict.assoc f g h) := (rfl)

@[simp]
theorem associator_inv {a b c d : TightBicat D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (Bicategory.associator f g h).inv = eqToHom (Bicategory.Strict.assoc f g h).symm := (rfl)

/-- The tight 2-category `TightBicat D` is locally discrete iff the unit functor
`PseudoDoubleCategory.unit D : D ⥤ LooseArrow D` is full. -/
theorem isLocallyDiscrete_iff_full_unit :
    Bicategory.IsLocallyDiscrete (TightBicat D) ↔ (PseudoDoubleCategory.unit D).Full := by
  constructor
  · intro _
    refine Functor.Full.mk fun {a b} φ => ?_
    rcases φ with ⟨g, f, α⟩
    let f' : TightBicat.mk a ⟶ TightBicat.mk b := ⟨f⟩
    let g' : TightBicat.mk a ⟶ TightBicat.mk b := ⟨g⟩
    have hfg : f' = g' := IsDiscrete.eq_of_hom (α : f' ⟶ g')
    obtain rfl : f = g := congrArg Hom.hom hfg
    have hα : @Eq (f' ⟶ f') α (𝟙 f') := Subsingleton.elim _ _
    exact ⟨f, LooseArrow.Hom.ext' rfl rfl (heq_of_eq hα.symm)⟩
  · intro _ a b
    have eq_of_hom : ∀ {f g : a ⟶ b}, (f ⟶ g) → f = g := by
      intro f g α
      obtain ⟨h, hh⟩ := (PseudoDoubleCategory.unit D).map_surjective (⟨g.hom, f.hom, α⟩ :
        (PseudoDoubleCategory.unit D).obj a.obj ⟶ (PseudoDoubleCategory.unit D).obj b.obj)
      exact hom_ext
        ((congrArg LooseArrow.Hom.right hh).symm.trans (congrArg LooseArrow.Hom.left hh))
    refine { eq_of_hom := eq_of_hom, subsingleton := fun f g => ⟨fun α β => ?_⟩ }
    obtain rfl := eq_of_hom α
    have eq_unitCell : ∀ γ : f ⟶ f, γ = unitCell f.hom := by
      intro γ
      obtain ⟨h, hh⟩ := (PseudoDoubleCategory.unit D).map_surjective (⟨f.hom, f.hom, γ⟩ :
        (PseudoDoubleCategory.unit D).obj a.obj ⟶ (PseudoDoubleCategory.unit D).obj b.obj)
      have hh' : h = f.hom := congrArg LooseArrow.Hom.left hh
      have hc : unitCell h ≍ γ := congr_arg_heq LooseArrow.Hom.cell hh
      subst hh'
      exact (eq_of_heq hc).symm
    exact (eq_unitCell α).trans (eq_unitCell β).symm

end Bicategory

end TightBicat

end TauCeti
