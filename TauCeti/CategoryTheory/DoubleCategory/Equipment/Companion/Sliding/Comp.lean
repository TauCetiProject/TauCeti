/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Composition compatibility for companion sliding

This file shows that `TauCeti.Companion.slideEquiv` is compatible with tight vertical composition
(`Companion.comp`) and loose horizontal composition (`hcomp`), matching Mathlib's pasting
operations `CategoryTheory.Bicategory.rightAdjointSquare.vcomp` and
`CategoryTheory.Bicategory.rightAdjointSquare.hcomp` in `LooseBicat D`.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

namespace Companion

section VComp

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The top bend of a composite companion reassociates into the composite of the individual
top bends. -/
theorem comp_bendTop_vcomp_associatorInv {a b d f' : D} {g₁ : b ⟶ d} {g₂ : d ⟶ f'}
    (G₁ : Companion g₁) (G₂ : Companion g₂) (m : Loose a b) :
    vcomp ((G₁.comp G₂).bendTop m) (associatorInv m G₁.loose G₂.loose)
        (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)) =
      vcomp (G₁.bendTop m) (G₂.bendTop (m ⊙ G₁.loose)) (Category.id_comp (𝟙 a)) rfl := by
  simp only [bendTop_def, Companion.comp_loose, Companion.comp_unit]
  rw [hcomp_cellId_vcomp, hcomp_cellId_vcomp, globular_vcomp_vcomp, vcomp_vcomp_globular,
    associatorInv_naturality, vcomp_globular_vcomp]
  conv_lhs =>
    arg 2
    rw [← globular_vcomp_vcomp, hcomp_rightUnitorInv_vcomp_associatorInv, hcomp_cellId]
  rw [← bendTop_def, ← globular_vcomp_vcomp, ← bendTop_def]

/-- The bottom bend of a composite companion reassociates into the composite of the individual
bottom bends. -/
theorem associatorInv_vcomp_comp_bendBot {a c e f' : D} {f₁ : a ⟶ c} {f₂ : c ⟶ e}
    (F₁ : Companion f₁) (F₂ : Companion f₂) (p : Loose e f') :
    vcomp (associatorInv F₁.loose F₂.loose p) ((F₁.comp F₂).bendBot p)
        (Category.id_comp (f₁ ≫ f₂)) (Category.id_comp (𝟙 f')) =
      vcomp (F₁.bendBot (F₂.loose ⊙ p)) (F₂.bendBot p) rfl (Category.comp_id (𝟙 f')) := by
  conv_lhs => simp only [bendBot_def, Companion.comp_loose, Companion.comp_counit]
  rw [hcomp_vcomp_cellId, hcomp_vcomp_cellId, ← vcomp_vcomp_globular, ← globular_vcomp_vcomp,
    ← globular_vcomp_vcomp, ← associatorInv_naturality, hcomp_cellId]
  conv_lhs =>
    arg 1; arg 1
    rw [vcomp_globular_vcomp, associatorInv_vcomp_hcomp_leftUnitor, ← bendBot_def]
  rw [vcomp_vcomp_globular, ← bendBot_def]

private theorem slideEquiv_symm_vcomp_top {a b c d f' : D}
    {g₁ : b ⟶ d} {g₂ : d ⟶ f'} {f₁ : a ⟶ c}
    (F₁ : Companion f₁) (G₁ : Companion g₁) (G₂ : Companion g₂)
    (m : Loose a b) (n : Loose c d)
    (φ₁ : Globular (m ⊙ G₁.loose) (F₁.loose ⊙ n)) :
    vcomp
        (vcomp
          (vcomp ((G₁.comp G₂).bendTop m) (associatorInv m G₁.loose G₂.loose)
            (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)))
          (hcomp φ₁ (cellId G₂.loose))
          (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)))
        (associator F₁.loose n G₂.loose)
        (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)) =
      vcomp
        (vcomp (G₁.bendTop m) φ₁ (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
        (hcomp (cellId F₁.loose) (G₂.bendTop n))
        (Category.comp_id (𝟙 a)) rfl := by
  -- Separate the two top bends, move `φ₁` past `G₂.bendTop`, and reassociate across `F₁.loose`.
  rw [comp_bendTop_vcomp_associatorInv]
  conv_lhs =>
    arg 1
    rw [vcomp_vcomp_globular, bendTop_vcomp_whiskerRight, ← vcomp_globular_vcomp]
  rw [vcomp_vcomp_globular, bendTop_looseComp_vcomp_associator]

private theorem slideEquiv_symm_vcomp_step {a b c d e f' : D}
    {f₁ : a ⟶ c} {f₂ : c ⟶ e} {g₁ : b ⟶ d} {g₂ : d ⟶ f'}
    (F₁ : Companion f₁) (F₂ : Companion f₂) (G₁ : Companion g₁) (G₂ : Companion g₂)
    {m : Loose a b} {n : Loose c d} {p : Loose e f'}
    (φ₁ : Globular (m ⊙ G₁.loose) (F₁.loose ⊙ n))
    (φ₂ : Globular (n ⊙ G₂.loose) (F₂.loose ⊙ p)) :
    vcomp
        (vcomp
          (vcomp (G₁.bendTop m) φ₁ (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
          (hcomp (cellId F₁.loose) (G₂.bendTop n))
          (Category.comp_id (𝟙 a)) rfl)
        (vcomp (hcomp (cellId F₁.loose) φ₂)
          (vcomp (F₁.bendBot (F₂.loose ⊙ p)) (F₂.bendBot p) rfl (Category.comp_id (𝟙 f')))
          (Category.id_comp (f₁ ≫ f₂)) (Category.id_comp (𝟙 f')))
        (Category.id_comp (f₁ ≫ f₂)) (Category.comp_id (g₁ ≫ g₂)) =
      vcomp ((slideEquiv F₁ G₁ m n).symm φ₁) ((slideEquiv F₂ G₂ n p).symm φ₂) rfl rfl := by
  -- Move `φ₂` and `G₂.bendTop n` past `F₁.bendBot`, then regroup into the two inverse slides.
  conv_lhs =>
    arg 2
    rw [← globular_vcomp_vcomp, whiskerLeft_vcomp_bendBot]
  rw [vcomp_assoc_right_idLeft_middle_idRight_right,
    ← vcomp_assoc_right_idLeft_left_idRight_middle,
    ← vcomp_vcomp_globular, whiskerLeft_vcomp_bendBot]
  conv_lhs =>
    arg 2
    rw [vcomp_globular_vcomp, vcomp_assoc_right_idLeft_middle_idRight_right]
  rw [← vcomp_assoc_right_idLeft_left_idRight_middle]
  conv_lhs =>
    arg 2
    rw [← vcomp_globular_vcomp]
  rw [slideEquiv_symm_apply, slideEquiv_symm_apply]

/-- Inverse companion sliding sends a vertical pasting of arbitrary right-adjoint squares to
tight vertical composition of the corresponding framed cells. -/
theorem slideEquiv_symm_vcomp {a b c d e f' : D}
    {f₁ : a ⟶ c} {f₂ : c ⟶ e} {g₁ : b ⟶ d} {g₂ : d ⟶ f'}
    (F₁ : Companion f₁) (F₂ : Companion f₂) (G₁ : Companion g₁) (G₂ : Companion g₂)
    {m : Loose a b} {n : Loose c d} {p : Loose e f'}
    (φ₁ : Globular (m ⊙ G₁.loose) (F₁.loose ⊙ n))
    (φ₂ : Globular (n ⊙ G₂.loose) (F₂.loose ⊙ p)) :
    (slideEquiv (F₁.comp F₂) (G₁.comp G₂) m p).symm
        (CategoryTheory.Bicategory.rightAdjointSquare.vcomp
          (a := (⟨b⟩ : LooseBicat D)) (b := ⟨a⟩) (c := ⟨d⟩) (d := ⟨c⟩) (e := ⟨f'⟩) (f := ⟨e⟩)
          (r₁ := m) (g₁ := G₁.loose) (h₁ := F₁.loose) (r₂ := n)
          (g₂ := G₂.loose) (h₂ := F₂.loose) (r₃ := p) φ₁ φ₂) =
      vcomp ((slideEquiv F₁ G₁ m n).symm φ₁) ((slideEquiv F₂ G₂ n p).symm φ₂) rfl rfl := by
  -- Expand the pasted square and use the top and bottom bend factorizations to separate its slides.
  let φ : Globular (m ⊙ (G₁.comp G₂).loose) ((F₁.comp F₂).loose ⊙ p) :=
    CategoryTheory.Bicategory.rightAdjointSquare.vcomp
      (a := (⟨b⟩ : LooseBicat D)) (b := ⟨a⟩) (c := ⟨d⟩) (d := ⟨c⟩) (e := ⟨f'⟩) (f := ⟨e⟩)
      (r₁ := m) (g₁ := G₁.loose) (h₁ := F₁.loose) (r₂ := n)
      (g₂ := G₂.loose) (h₂ := F₂.loose) (r₃ := p) φ₁ φ₂
  -- Rewriting cannot infer the composite companions' loose arrows through the pasted square.
  -- Give that square its globular type before expanding the inverse slide.
  change (slideEquiv (F₁.comp F₂) (G₁.comp G₂) m p).symm φ = _
  rw [slideEquiv_symm_apply]
  have hreassoc :
      vcomp ((G₁.comp G₂).bendTop m) φ (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)) =
        vcomp
          (vcomp
            (vcomp
              (vcomp ((G₁.comp G₂).bendTop m) (associatorInv m G₁.loose G₂.loose)
                (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)))
              (hcomp φ₁ (cellId G₂.loose))
              (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)))
            (associator F₁.loose n G₂.loose)
            (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)))
          (vcomp (hcomp (cellId F₁.loose) φ₂) (associatorInv F₁.loose F₂.loose p)
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)) := by
    simp only [φ, CategoryTheory.Bicategory.rightAdjointSquare.vcomp,
      LooseBicat.associator_inv, LooseBicat.associator_hom, LooseBicat.whiskerLeft_def,
      LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
      LooseBicat.hom_comp_def, vcomp_vcomp_globular]
    exact (vcomp_vcomp_globular ((G₁.comp G₂).bendTop m) _ _).symm
  rw [hreassoc]
  conv_lhs =>
    arg 1; arg 1
    exact slideEquiv_symm_vcomp_top F₁ G₁ G₂ m n φ₁
  refine (vcomp_globular_vcomp _ _ _).trans ?_
  refine Eq.trans ?_ (slideEquiv_symm_vcomp_step F₁ F₂ G₁ G₂ φ₁ φ₂)
  congr 1
  exact (globular_vcomp_vcomp _ _ _).trans
    (congrArg (vcomp _ · _ _) (associatorInv_vcomp_comp_bendBot F₁ F₂ p))

/-- `Companion.slideEquiv` sends tight vertical composition of cells to vertical composition of
right-adjoint squares. -/
theorem slideEquiv_vcomp {a b c d e f' : D}
    {f₁ : a ⟶ c} {f₂ : c ⟶ e} {g₁ : b ⟶ d} {g₂ : d ⟶ f'}
    (F₁ : Companion f₁) (F₂ : Companion f₂) (G₁ : Companion g₁) (G₂ : Companion g₂)
    {m : Loose a b} {n : Loose c d} {p : Loose e f'}
    (α : Cell m n f₁ g₁) (β : Cell n p f₂ g₂) :
    slideEquiv (F₁.comp F₂) (G₁.comp G₂) m p (vcomp α β rfl rfl) =
      CategoryTheory.Bicategory.rightAdjointSquare.vcomp
        (a := (⟨b⟩ : LooseBicat D)) (b := ⟨a⟩) (c := ⟨d⟩) (d := ⟨c⟩) (e := ⟨f'⟩) (f := ⟨e⟩)
        (r₁ := m) (g₁ := G₁.loose) (h₁ := F₁.loose) (r₂ := n)
        (g₂ := G₂.loose) (h₂ := F₂.loose) (r₃ := p)
        (slideEquiv F₁ G₁ m n α) (slideEquiv F₂ G₂ n p β) := by
  have h := (slideEquiv_symm_vcomp F₁ F₂ G₁ G₂ (slideEquiv F₁ G₁ m n α)
    (slideEquiv F₂ G₂ n p β)).symm
  simp only [Equiv.symm_apply_apply] at h
  exact (congrArg ((F₁.comp F₂).slideEquiv (G₁.comp G₂) m p) h).trans
    (Equiv.apply_symm_apply _ _)

end VComp

section HComp

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem slideEquiv_symm_hcomp_step {a b c a' b' c' : D}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Companion h)
    {m₁ : Loose a b} {m₂ : Loose b c} {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    (φ₁ : Globular (m₁ ⊙ G.loose) (F.loose ⊙ n₁))
    (φ₂ : Globular (m₂ ⊙ H.loose) (G.loose ⊙ n₂)) :
    vcomp
        (vcomp
          (hcomp (cellId m₁) (vcomp (H.bendTop m₂) φ₂
            (Category.comp_id (𝟙 b)) (Category.comp_id h)))
          (associatorInv m₁ G.loose n₂) (Category.comp_id (𝟙 a)) (Category.comp_id h))
        (hcomp (vcomp φ₁ (F.bendBot n₁) (Category.id_comp f) (Category.id_comp (𝟙 b')))
          (cellId n₂))
        (Category.id_comp f) (Category.comp_id h) =
      hcomp ((slideEquiv F G m₁ n₁).symm φ₁) ((slideEquiv G H m₂ n₂).symm φ₂) := by
  -- Insert the middle bend triangle and factor both sides into the two inverse slides.
  rw [← hcomp_bendTop_bendBot G m₁ n₂, vcomp_hcomp_cellId_left, vcomp_hcomp_hcomp_cellId_right,
    ← vcomp_globular_vcomp, slideEquiv_symm_apply, slideEquiv_symm_apply]

private theorem slideEquiv_symm_hcomp_reassoc {a b c a' b' c' : D}
    {f : a ⟶ a'} {h : c ⟶ c'}
    (F : Companion f) (G_loose : Loose b b') (H : Companion h)
    {m₁ : Loose a b} {m₂ : Loose b c} {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    (φ₁ : Globular (m₁ ⊙ G_loose) (F.loose ⊙ n₁))
    (φ₂ : Globular (m₂ ⊙ H.loose) (G_loose ⊙ n₂)) :
    vcomp
        (H.bendTop (m₁ ⊙ m₂))
        (vcomp (associator m₁ m₂ H.loose)
          (vcomp (hcomp (cellId m₁) φ₂)
            (vcomp (associatorInv m₁ G_loose n₂)
              (vcomp (hcomp φ₁ (cellId n₂)) (associator F.loose n₁ n₂)
                (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c')))
              (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c')))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c')))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c')))
        (Category.comp_id (𝟙 a)) (Category.comp_id h) =
      vcomp
        (vcomp (hcomp (cellId m₁) (vcomp (H.bendTop m₂) φ₂
            (Category.comp_id (𝟙 b)) (Category.comp_id h)))
          (associatorInv m₁ G_loose n₂) (Category.comp_id (𝟙 a)) (Category.comp_id h))
        (vcomp (hcomp φ₁ (cellId n₂)) (associator F.loose n₁ n₂)
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c')))
        (Category.comp_id (𝟙 a)) (Category.comp_id h) := by
  -- Move the top bend through the associators and whiskering, leaving the bottom bend in place.
  conv_lhs =>
    rw [← vcomp_vcomp_globular (α := H.bendTop (m₁ ⊙ m₂)),
      ← vcomp_vcomp_globular (β := hcomp (cellId m₁) φ₂),
      ← vcomp_vcomp_globular (β := associatorInv m₁ G_loose n₂)]
    arg 1; arg 1
    rw [bendTop_looseComp_vcomp_associator H m₁ m₂, ← hcomp_cellId_vcomp]

/-- Inverse companion sliding sends a horizontal pasting of arbitrary right-adjoint squares to
loose horizontal composition of the corresponding framed cells. The right square comes first
in Mathlib's pasting order. -/
theorem slideEquiv_symm_hcomp {a b c a' b' c' : D}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Companion h)
    {m₁ : Loose a b} {m₂ : Loose b c} {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    (φ₁ : Globular (m₁ ⊙ G.loose) (F.loose ⊙ n₁))
    (φ₂ : Globular (m₂ ⊙ H.loose) (G.loose ⊙ n₂)) :
    (slideEquiv F H (m₁ ⊙ m₂) (n₁ ⊙ n₂)).symm
        (CategoryTheory.Bicategory.rightAdjointSquare.hcomp
          (a := (⟨c⟩ : LooseBicat D)) (b := ⟨b⟩) (c := ⟨a⟩) (d := ⟨c'⟩) (e := ⟨b'⟩) (f := ⟨a'⟩)
          (r₁ := m₂) (g := H.loose) (h := G.loose) (r₂ := n₂)
          (r₃ := m₁) (k := F.loose) (r₄ := n₁) φ₂ φ₁) =
      hcomp ((slideEquiv F G m₁ n₁).symm φ₁) ((slideEquiv G H m₂ n₂).symm φ₂) := by
  -- Separate the top and bottom bends, then cancel the shared middle companion pair.
  rw [slideEquiv_symm_apply F H (m₁ ⊙ m₂) (n₁ ⊙ n₂)]
  simp only [CategoryTheory.Bicategory.rightAdjointSquare.hcomp,
    LooseBicat.associator_inv, LooseBicat.associator_hom, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    LooseBicat.hom_comp_def]
  conv_lhs =>
    arg 1
    exact slideEquiv_symm_hcomp_reassoc F G.loose H φ₁ φ₂
  rw [vcomp_globular_vcomp]
  conv_lhs =>
    arg 2
    rw [globular_vcomp_vcomp, associator_vcomp_bendBot_looseComp F n₁ n₂, ← hcomp_vcomp_cellId]
  exact slideEquiv_symm_hcomp_step F G H φ₁ φ₂

/-- `Companion.slideEquiv` sends loose horizontal composition of cells to horizontal composition of
right-adjoint squares (with the right cell's square first in Mathlib's pasting order). -/
theorem slideEquiv_hcomp {a b c a' b' c' : D}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Companion h)
    {m₁ : Loose a b} {m₂ : Loose b c} {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    (α : Cell m₁ n₁ f g) (β : Cell m₂ n₂ g h) :
    slideEquiv F H (m₁ ⊙ m₂) (n₁ ⊙ n₂) (hcomp α β) =
      CategoryTheory.Bicategory.rightAdjointSquare.hcomp
        (a := (⟨c⟩ : LooseBicat D)) (b := ⟨b⟩) (c := ⟨a⟩) (d := ⟨c'⟩) (e := ⟨b'⟩) (f := ⟨a'⟩)
        (r₁ := m₂) (g := H.loose) (h := G.loose) (r₂ := n₂)
        (r₃ := m₁) (k := F.loose) (r₄ := n₁)
        (slideEquiv G H m₂ n₂ β) (slideEquiv F G m₁ n₁ α) := by
  have hs := (slideEquiv_symm_hcomp F G H
    (slideEquiv F G m₁ n₁ α) (slideEquiv G H m₂ n₂ β)).symm
  simp only [Equiv.symm_apply_apply] at hs
  exact (congrArg (F.slideEquiv H (m₁ ⊙ m₂) (n₁ ⊙ n₂)) hs).trans
    (Equiv.apply_symm_apply _ _)

end HComp

end Companion

end TauCeti
