/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Sliding.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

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

section UnitorCoherence

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem whiskerLeft_rightUnitorInv_vcomp_associatorInv {a b c : D}
    (m : Loose a b) (n : Loose b c) :
    vcomp (hcomp (cellId m) (rightUnitorInv n)) (associatorInv m n (looseId c))
        (Category.id_comp _) (Category.id_comp _) =
      rightUnitorInv (m ⊙ n) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let m' : a' ⟶ b' := m; let n' : b' ⟶ c' := n
  have hb : CategoryTheory.Bicategory.whiskerLeft m'
      (CategoryTheory.Bicategory.rightUnitor n').inv ≫
      (CategoryTheory.Bicategory.associator m' n' (𝟙 c')).inv =
      (CategoryTheory.Bicategory.rightUnitor (m' ≫ n')).inv := by bicategory
  dsimp only [a', b', c', m', n', Quiver.Hom, CategoryStruct.comp, CategoryStruct.id,
    Bicategory.homCategory, LooseHom.category, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct] at hb
  simpa only [LooseBicat.rightUnitor_inv, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, Globular.comp_def, Globular.whiskerLeft_def] using hb

private theorem associatorInv_vcomp_whiskerRight_leftUnitor {a b c : D}
    (n : Loose a b) (p : Loose b c) :
    vcomp (associatorInv (looseId a) n p) (hcomp (leftUnitor n) (cellId p))
        (Category.id_comp _) (Category.id_comp _) =
      leftUnitor (n ⊙ p) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let n' : a' ⟶ b' := n; let p' : b' ⟶ c' := p
  have hb : (CategoryTheory.Bicategory.associator (𝟙 a') n' p').inv ≫
      CategoryTheory.Bicategory.whiskerRight
        (CategoryTheory.Bicategory.leftUnitor n').hom p' =
      (CategoryTheory.Bicategory.leftUnitor (n' ≫ p')).hom := by bicategory
  dsimp only [a', b', c', n', p', Quiver.Hom, CategoryStruct.comp, CategoryStruct.id,
    Bicategory.homCategory, LooseHom.category, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct] at hb
  simpa only [LooseBicat.leftUnitor_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerRight_def, Globular.comp_def, Globular.whiskerRight_def] using hb

end UnitorCoherence

section VComp

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem slideEquiv_symm_vcomp_top_left {a b d f' : D}
    {g₁ : b ⟶ d} {g₂ : d ⟶ f'}
    (G₁ : Companion g₁) (G₂ : Companion g₂) (m : Loose a b) :
    vcomp (vcomp (rightUnitorInv m)
        (hcomp (cellId m) (vcomp (vcomp G₁.unit (rightUnitorInv G₁.loose)
          (Category.comp_id (𝟙 b)) (Category.comp_id g₁))
          (hcomp (cellId G₁.loose) G₂.unit) (Category.id_comp (𝟙 b)) rfl))
        (Category.id_comp (𝟙 a)) (Category.id_comp (g₁ ≫ g₂)))
      (associatorInv m G₁.loose G₂.loose)
      (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)) =
      vcomp
        (vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
            (Category.id_comp (𝟙 a)) (Category.id_comp g₁))
          (rightUnitorInv (m ⊙ G₁.loose)) (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
        (hcomp (cellId (m ⊙ G₁.loose)) G₂.unit)
        (Category.comp_id (𝟙 a)) (rfl) := by
  conv_lhs =>
    arg 1; arg 2
    rw [← PseudoDoubleCategory.id_vcomp (cellId m),
      PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a))
        (hg := Category.id_comp (𝟙 b)) (hh := rfl)]
    arg 1
    rw [← PseudoDoubleCategory.id_vcomp (cellId m),
      PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a))
        (hg := Category.id_comp (𝟙 b)) (hh := Category.comp_id g₁)]
  conv_lhs =>
    arg 1; arg 2
    rw [PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) G₁.unit)
        (hcomp (cellId m) (rightUnitorInv G₁.loose))
        (hcomp (cellId m) (hcomp (cellId G₁.loose) G₂.unit))
        (f₁₂ := 𝟙 a) (g₁₂ := g₁) (f₂₃ := 𝟙 a) (g₂₃ := g₂)]
  rw [← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) (hcomp (cellId m) G₁.unit) _
      (f₁₂ := 𝟙 a) (g₁₂ := g₁),
    PseudoDoubleCategory.vcomp_assoc (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g₁)) _ (associatorInv m G₁.loose G₂.loose)
        (f₁₂ := 𝟙 a) (g₁₂ := g₁ ≫ g₂) (f₂₃ := 𝟙 a) (g₂₃ := g₂),
    vcomp_vcomp_globular (α := hcomp (cellId m) (rightUnitorInv G₁.loose))
      (β := hcomp (cellId m) (hcomp (cellId G₁.loose) G₂.unit))
      (γ := associatorInv m G₁.loose G₂.loose),
    PseudoDoubleCategory.associatorInv_naturality (cellId m) (cellId G₁.loose) G₂.unit,
    ← globular_vcomp_vcomp (α := hcomp (cellId m) (rightUnitorInv G₁.loose))
      (β := associatorInv m G₁.loose (looseId d))
      (γ := hcomp (hcomp (cellId m) (cellId G₁.loose)) G₂.unit),
    whiskerLeft_rightUnitorInv_vcomp_associatorInv m G₁.loose,
    PseudoDoubleCategory.hcomp_cellId m G₁.loose,
    ← PseudoDoubleCategory.vcomp_assoc (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp g₁)) (rightUnitorInv (m ⊙ G₁.loose))
      (hcomp (cellId (m ⊙ G₁.loose)) G₂.unit) (f₁₂ := 𝟙 a) (g₁₂ := g₁)]

private theorem slideEquiv_symm_vcomp_top_right {a c d f' : D} {f₁ : a ⟶ c} {g₂ : d ⟶ f'}
    (F₁ : Companion f₁) (G₂ : Companion g₂) (n : Loose c d) :
    vcomp
        (vcomp (rightUnitorInv (F₁.loose ⊙ n)) (hcomp (cellId (F₁.loose ⊙ n)) G₂.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp g₂))
        (associator F₁.loose n G₂.loose)
        (Category.comp_id (𝟙 a)) (Category.comp_id g₂) =
      vcomp (hcomp (cellId F₁.loose) (rightUnitorInv n))
        (hcomp (cellId F₁.loose) (hcomp (cellId n) G₂.unit))
        (Category.id_comp (𝟙 a)) (Category.id_comp g₂) := by
  rw [vcomp_vcomp_globular (α := rightUnitorInv (F₁.loose ⊙ n))
      (β := hcomp (cellId (F₁.loose ⊙ n)) G₂.unit) (γ := associator F₁.loose n G₂.loose),
    ← PseudoDoubleCategory.hcomp_cellId F₁.loose n,
    PseudoDoubleCategory.associator_naturality (cellId F₁.loose) (cellId n) G₂.unit,
    ← globular_vcomp_vcomp (α := rightUnitorInv (F₁.loose ⊙ n))
      (β := associator F₁.loose n (looseId d))
      (γ := hcomp (cellId F₁.loose) (hcomp (cellId n) G₂.unit)),
    PseudoDoubleCategory.rightUnitorInv_vcomp_associator F₁.loose n]

private theorem slideEquiv_symm_vcomp_top {a b c d f' : D}
    {g₁ : b ⟶ d} {g₂ : d ⟶ f'} {f₁ : a ⟶ c}
    (F₁ : Companion f₁) (G₁ : Companion g₁) (G₂ : Companion g₂)
    (m : Loose a b) (n : Loose c d)
    (φ₁ : Globular (m ⊙ G₁.loose) (F₁.loose ⊙ n)) :
    vcomp
        (vcomp
          (vcomp
            (vcomp (rightUnitorInv m)
              (hcomp (cellId m) (vcomp (vcomp G₁.unit (rightUnitorInv G₁.loose)
                (Category.comp_id (𝟙 b)) (Category.comp_id g₁))
                (hcomp (cellId G₁.loose) G₂.unit) (Category.id_comp (𝟙 b)) rfl))
              (Category.id_comp (𝟙 a)) (Category.id_comp (g₁ ≫ g₂)))
            (associatorInv m G₁.loose G₂.loose)
            (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)))
          (hcomp φ₁ (cellId G₂.loose))
          (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)))
        (associator F₁.loose n G₂.loose)
        (Category.comp_id (𝟙 a)) (Category.comp_id (g₁ ≫ g₂)) =
      vcomp
        (vcomp
          (vcomp
            (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
              (Category.id_comp (𝟙 a)) (Category.id_comp g₁))
            φ₁ (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
          (hcomp (cellId F₁.loose) (rightUnitorInv n))
          (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
        (hcomp (cellId F₁.loose) (hcomp (cellId n) G₂.unit))
        (Category.comp_id (𝟙 a)) (rfl) := by
  rw [slideEquiv_symm_vcomp_top_left G₁ G₂ m,
    PseudoDoubleCategory.vcomp_assoc (vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g₁))
      (rightUnitorInv (m ⊙ G₁.loose)) (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
      (hcomp (cellId (m ⊙ G₁.loose)) G₂.unit) (hcomp φ₁ (cellId G₂.loose))
      (f₁₂ := 𝟙 a) (g₁₂ := g₁ ≫ g₂) (f₂₃ := 𝟙 a) (g₂₃ := g₂),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id (𝟙 a))
      (hg := Category.id_comp (𝟙 d)) (hh := Category.comp_id g₂),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_id φ₁, ← PseudoDoubleCategory.id_vcomp G₂.unit,
    PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a))
      (hg := Category.comp_id (𝟙 d)) (hh := Category.id_comp g₂),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g₁))
      (rightUnitorInv (m ⊙ G₁.loose)) (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
      (hcomp φ₁ (cellId (looseId d))) (hcomp (cellId (F₁.loose ⊙ n)) G₂.unit)
      (f₁₂ := 𝟙 a) (g₁₂ := g₁) (f₂₃ := 𝟙 a) (g₂₃ := g₂),
    vcomp_vcomp_globular (α := vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp g₁)) (β := rightUnitorInv (m ⊙ G₁.loose))
      (γ := hcomp φ₁ (cellId (looseId d))),
    ← PseudoDoubleCategory.unitCell_id d, ← PseudoDoubleCategory.rightUnitorInv_naturality φ₁,
    ← vcomp_vcomp_globular (α := vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp g₁)) (β := φ₁)
      (γ := rightUnitorInv (F₁.loose ⊙ n)),
    PseudoDoubleCategory.vcomp_assoc (vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g₁))
      φ₁ (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
      (rightUnitorInv (F₁.loose ⊙ n)) (hcomp (cellId (F₁.loose ⊙ n)) G₂.unit)
      (f₁₂ := 𝟙 a) (g₁₂ := g₁) (f₂₃ := 𝟙 a) (g₂₃ := g₂),
    PseudoDoubleCategory.vcomp_assoc (vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g₁))
      φ₁ (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
      (vcomp (rightUnitorInv (F₁.loose ⊙ n)) (hcomp (cellId (F₁.loose ⊙ n)) G₂.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g₂))
      (associator F₁.loose n G₂.loose) (f₁₂ := 𝟙 a) (g₁₂ := g₁ ≫ g₂)
      (f₂₃ := 𝟙 a) (g₂₃ := g₂),
    slideEquiv_symm_vcomp_top_right F₁ G₂ n,
    ← PseudoDoubleCategory.vcomp_assoc (vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g₁))
      φ₁ (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
      (hcomp (cellId F₁.loose) (rightUnitorInv n))
      (hcomp (cellId F₁.loose) (hcomp (cellId n) G₂.unit))
      (f₁₂ := 𝟙 a) (g₁₂ := g₁) (f₂₃ := 𝟙 a) (g₂₃ := g₂)]

private theorem slideEquiv_symm_vcomp_bot {a c e f' : D}
    {f₁ : a ⟶ c} {f₂ : c ⟶ e}
    (F₁ : Companion f₁) (F₂ : Companion f₂) (p : Loose e f') :
    vcomp
        (vcomp (associatorInv F₁.loose F₂.loose p)
          (hcomp (vcomp (vcomp (hcomp F₁.counit (cellId F₂.loose)) (leftUnitor F₂.loose)
            (Category.comp_id f₁) (Category.comp_id (𝟙 e)))
            F₂.counit rfl (Category.comp_id (𝟙 e))) (cellId p))
          (Category.id_comp (f₁ ≫ f₂)) (Category.id_comp (𝟙 f')))
        (leftUnitor p) (Category.comp_id (f₁ ≫ f₂)) (Category.comp_id (𝟙 f')) =
      vcomp
        (hcomp F₁.counit (cellId (F₂.loose ⊙ p)))
        (vcomp (leftUnitor (F₂.loose ⊙ p))
          (vcomp (hcomp F₂.counit (cellId p)) (leftUnitor p)
            (Category.comp_id f₂) (Category.comp_id (𝟙 f')))
          (Category.id_comp f₂) (Category.id_comp (𝟙 f')))
        rfl (Category.comp_id (𝟙 f')) := by
  conv_lhs =>
    arg 1; arg 2
    rw [← PseudoDoubleCategory.vcomp_id (cellId p),
      PseudoDoubleCategory.interchange (hf := rfl) (hg := Category.comp_id (𝟙 e))
        (hh := Category.comp_id (𝟙 f'))]
    arg 1
    rw [← PseudoDoubleCategory.vcomp_id (cellId p),
      PseudoDoubleCategory.interchange (hf := Category.comp_id f₁) (hg := Category.comp_id (𝟙 e))
        (hh := Category.comp_id (𝟙 f'))]
  rw [← globular_vcomp_vcomp (α := associatorInv F₁.loose F₂.loose p)
      (β := vcomp (hcomp (hcomp F₁.counit (cellId F₂.loose)) (cellId p))
        (hcomp (leftUnitor F₂.loose) (cellId p)) (Category.comp_id f₁) (Category.comp_id (𝟙 f')))
      (γ := hcomp F₂.counit (cellId p)),
    ← globular_vcomp_vcomp (α := associatorInv F₁.loose F₂.loose p)
      (β := hcomp (hcomp F₁.counit (cellId F₂.loose)) (cellId p))
      (γ := hcomp (leftUnitor F₂.loose) (cellId p)),
    ← PseudoDoubleCategory.associatorInv_naturality F₁.counit (cellId F₂.loose) (cellId p),
    PseudoDoubleCategory.hcomp_cellId F₂.loose p,
    vcomp_globular_vcomp (α := hcomp F₁.counit (cellId (F₂.loose ⊙ p)))
      (β := associatorInv (looseId c) F₂.loose p),
    associatorInv_vcomp_whiskerRight_leftUnitor F₂.loose p,
    PseudoDoubleCategory.vcomp_assoc _
      (hcomp F₂.counit (cellId p)) (leftUnitor p)
      (f₁₂ := f₁ ≫ f₂) (g₁₂ := 𝟙 f') (f₂₃ := f₂) (g₂₃ := 𝟙 f'),
    PseudoDoubleCategory.vcomp_assoc (hcomp F₁.counit (cellId (F₂.loose ⊙ p)))
      (leftUnitor (F₂.loose ⊙ p))
      (vcomp (hcomp F₂.counit (cellId p)) (leftUnitor p)
        (Category.comp_id f₂) (Category.comp_id (𝟙 f')))
      (f₁₂ := f₁) (g₁₂ := 𝟙 f') (f₂₃ := f₂) (g₂₃ := 𝟙 f')]

private theorem slideEquiv_symm_vcomp_step_inner {a c d e f' : D}
    {f₁ : a ⟶ c} {f₂ : c ⟶ e} {g₂ : d ⟶ f'}
    (F₁ : Companion f₁) (F₂ : Companion f₂) (G₂ : Companion g₂)
    {n : Loose c d} {p : Loose e f'} (φ₂ : Globular (n ⊙ G₂.loose) (F₂.loose ⊙ p)) :
    vcomp
        (vcomp (hcomp (cellId F₁.loose) (rightUnitorInv n))
          (hcomp (cellId F₁.loose) (hcomp (cellId n) G₂.unit))
          (Category.id_comp (𝟙 a)) (Category.id_comp g₂))
        (vcomp (hcomp (cellId F₁.loose) φ₂) (hcomp F₁.counit (cellId (F₂.loose ⊙ p)))
          (Category.id_comp f₁) (Category.id_comp (𝟙 f')))
        (Category.id_comp f₁) (Category.comp_id g₂) =
      vcomp (hcomp F₁.counit (cellId n))
        (hcomp (cellId (looseId c))
          (vcomp (rightUnitorInv n) (vcomp (hcomp (cellId n) G₂.unit) φ₂
            (Category.comp_id (𝟙 c)) (Category.comp_id g₂))
            (Category.id_comp (𝟙 c)) (Category.id_comp g₂)))
        (Category.comp_id f₁) (Category.id_comp g₂) := by
  rw [← PseudoDoubleCategory.vcomp_assoc
      (vcomp (hcomp (cellId F₁.loose) (rightUnitorInv n))
        (hcomp (cellId F₁.loose) (hcomp (cellId n) G₂.unit))
        (Category.id_comp (𝟙 a)) (Category.id_comp g₂))
      (hcomp (cellId F₁.loose) φ₂) (hcomp F₁.counit (cellId (F₂.loose ⊙ p)))
      (f₁₂ := 𝟙 a) (g₁₂ := g₂) (f₂₃ := f₁) (g₂₃ := 𝟙 f'),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F₁.loose) (rightUnitorInv n))
      (hcomp (cellId F₁.loose) (hcomp (cellId n) G₂.unit)) (hcomp (cellId F₁.loose) φ₂)
      (f₁₂ := 𝟙 a) (g₁₂ := g₂) (f₂₃ := 𝟙 a) (g₂₃ := g₂),
    ← PseudoDoubleCategory.interchange (cellId F₁.loose) (cellId F₁.loose)
      (hcomp (cellId n) G₂.unit) φ₂ (hf := Category.id_comp (𝟙 a))
      (hg := Category.id_comp (𝟙 c)) (hh := Category.comp_id g₂),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (cellId F₁.loose) (cellId F₁.loose)
      (rightUnitorInv n) _ (hf := Category.id_comp (𝟙 a))
      (hg := Category.id_comp (𝟙 c)) (hh := Category.id_comp g₂),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (cellId F₁.loose) F₁.counit _
      (cellId (F₂.loose ⊙ p)) (hf := Category.id_comp f₁)
      (hg := Category.comp_id (𝟙 c)) (hh := Category.comp_id g₂),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
  conv_lhs =>
    rw [← PseudoDoubleCategory.vcomp_id F₁.counit,
      ← PseudoDoubleCategory.id_vcomp (vcomp (rightUnitorInv n) (vcomp (hcomp (cellId n) G₂.unit) φ₂
        (Category.comp_id (𝟙 c)) (Category.comp_id g₂))
        (Category.id_comp (𝟙 c)) (Category.id_comp g₂)),
      PseudoDoubleCategory.interchange (hf := Category.comp_id f₁)
        (hg := Category.id_comp (𝟙 c)) (hh := Category.id_comp g₂)]

private theorem slideEquiv_symm_vcomp_step {a b c d e f' : D}
    {f₁ : a ⟶ c} {f₂ : c ⟶ e} {g₁ : b ⟶ d} {g₂ : d ⟶ f'}
    (F₁ : Companion f₁) (F₂ : Companion f₂) (G₁ : Companion g₁) (G₂ : Companion g₂)
    {m : Loose a b} {n : Loose c d} {p : Loose e f'}
    (φ₁ : Globular (m ⊙ G₁.loose) (F₁.loose ⊙ n))
    (φ₂ : Globular (n ⊙ G₂.loose) (F₂.loose ⊙ p)) :
    vcomp
        (vcomp
          (vcomp
            (vcomp
              (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
                (Category.id_comp (𝟙 a)) (Category.id_comp g₁))
              φ₁ (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
            (hcomp (cellId F₁.loose) (rightUnitorInv n))
            (Category.comp_id (𝟙 a)) (Category.comp_id g₁))
          (hcomp (cellId F₁.loose) (hcomp (cellId n) G₂.unit))
          (Category.id_comp (𝟙 a)) rfl)
        (vcomp (hcomp (cellId F₁.loose) φ₂)
          (vcomp (hcomp F₁.counit (cellId (F₂.loose ⊙ p)))
            (vcomp (leftUnitor (F₂.loose ⊙ p))
              (vcomp (hcomp F₂.counit (cellId p)) (leftUnitor p)
                (Category.comp_id f₂) (Category.comp_id (𝟙 f')))
              (Category.id_comp f₂) (Category.id_comp (𝟙 f')))
            rfl (Category.comp_id (𝟙 f')))
          (Category.id_comp (f₁ ≫ f₂)) (Category.id_comp (𝟙 f')))
        (Category.id_comp (f₁ ≫ f₂)) (Category.comp_id (g₁ ≫ g₂)) =
      vcomp ((slideEquiv F₁ G₁ m n).symm φ₁) ((slideEquiv F₂ G₂ n p).symm φ₂) rfl rfl := by
  let top₁ := vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
    (Category.id_comp (𝟙 a)) (Category.id_comp g₁)) φ₁
    (Category.comp_id (𝟙 a)) (Category.comp_id g₁)
  let bot₂ := vcomp (hcomp F₂.counit (cellId p)) (leftUnitor p)
    (Category.comp_id f₂) (Category.comp_id (𝟙 f'))
  rw [vcomp_globular_vcomp (α := top₁) (β := hcomp (cellId F₁.loose) (rightUnitorInv n))
      (γ := hcomp (cellId F₁.loose) (hcomp (cellId n) G₂.unit)),
    PseudoDoubleCategory.vcomp_assoc top₁ _ _ (f₁₂ := 𝟙 a) (g₁₂ := g₁ ≫ g₂)
      (f₂₃ := f₁ ≫ f₂) (g₂₃ := g₂)]
  conv_lhs =>
    arg 2
    rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F₁.loose) φ₂)
        (hcomp F₁.counit (cellId (F₂.loose ⊙ p)))
        (vcomp (leftUnitor (F₂.loose ⊙ p)) bot₂ (Category.id_comp f₂) (Category.comp_id (𝟙 f')))
        (f₁₂ := f₁) (g₁₂ := 𝟙 f'),
      ← PseudoDoubleCategory.vcomp_assoc
        (vcomp (hcomp (cellId F₁.loose) (rightUnitorInv n))
          (hcomp (cellId F₁.loose) (hcomp (cellId n) G₂.unit))
          (Category.id_comp (𝟙 a)) (Category.id_comp g₂))
        (vcomp (hcomp (cellId F₁.loose) φ₂) (hcomp F₁.counit (cellId (F₂.loose ⊙ p)))
          (Category.id_comp f₁) (Category.id_comp (𝟙 f')))
        (vcomp (leftUnitor (F₂.loose ⊙ p)) bot₂ (Category.id_comp f₂) (Category.comp_id (𝟙 f')))
        (f₁₂ := f₁) (g₁₂ := g₂),
      slideEquiv_symm_vcomp_step_inner]
  rw [← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv n) (hcomp (cellId n) G₂.unit) φ₂
      (f₁₂ := 𝟙 c) (g₁₂ := g₂),
    PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId (looseId c)) _)
      (vcomp (leftUnitor (F₂.loose ⊙ p)) bot₂ (Category.id_comp f₂) (Category.id_comp (𝟙 f')))
      (f₁₂ := f₁) (g₁₂ := g₂) (f₂₃ := f₂) (g₂₃ := g₂)
      (f₁₂₃ := f₁ ≫ f₂) (g₁₂₃ := g₂),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId c)) _)
      (leftUnitor (F₂.loose ⊙ p)) bot₂
      (f₁₂ := 𝟙 c) (g₁₂ := g₂) (f₂₃ := f₂) (g₂₃ := 𝟙 f') (f₁₂₃ := f₂) (g₁₂₃ := g₂),
    ← PseudoDoubleCategory.unitCell_id c, PseudoDoubleCategory.leftUnitor_naturality _,
    PseudoDoubleCategory.vcomp_assoc (leftUnitor n) _ bot₂
      (f₁₂ := 𝟙 c) (g₁₂ := g₂) (f₂₃ := f₂) (g₂₃ := g₂) (f₁₂₃ := f₂) (g₁₂₃ := g₂),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp F₁.counit (cellId n)) (leftUnitor n) _
      (f₁₂ := f₁) (g₁₂ := 𝟙 d) (f₂₃ := f₂) (g₂₃ := g₂)
      (f₁₂₃ := f₁ ≫ f₂) (g₁₂₃ := g₂),
    ← PseudoDoubleCategory.vcomp_assoc top₁ (vcomp (hcomp F₁.counit (cellId n)) (leftUnitor n)
      (Category.comp_id f₁) (Category.comp_id (𝟙 d))) _
      (f₁₂ := f₁) (g₁₂ := g₁) (f₂₃ := f₁ ≫ f₂) (g₂₃ := g₂)
      (f₁₂₃ := f₁ ≫ f₂) (g₁₂₃ := g₁ ≫ g₂)]
  dsimp only [top₁, bot₂]
  simp only [slideEquiv_symm_apply]
  rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp F₁.counit (cellId n)) (leftUnitor n)
      (f₁₂ := f₁) (g₁₂ := g₁) (f₂₃ := f₁) (g₂₃ := 𝟙 d) (f₁₂₃ := f₁) (g₁₂₃ := g₁),
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp F₂.counit (cellId p)) (leftUnitor p)
      (f₁₂ := f₂) (g₁₂ := g₂) (f₂₃ := f₂) (g₂₃ := 𝟙 f') (f₁₂₃ := f₂) (g₁₂₃ := g₂)]

private theorem slideEquiv_symm_vcomp {a b c d e f' : D}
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
  let φ : Globular (m ⊙ (G₁.comp G₂).loose) ((F₁.comp F₂).loose ⊙ p) :=
    CategoryTheory.Bicategory.rightAdjointSquare.vcomp
      (a := (⟨b⟩ : LooseBicat D)) (b := ⟨a⟩) (c := ⟨d⟩) (d := ⟨c⟩) (e := ⟨f'⟩) (f := ⟨e⟩)
      (r₁ := m) (g₁ := G₁.loose) (h₁ := F₁.loose) (r₂ := n)
      (g₂ := G₂.loose) (h₂ := F₂.loose) (r₃ := p) φ₁ φ₂
  change (slideEquiv (F₁.comp F₂) (G₁.comp G₂) m p).symm φ = _
  rw [slideEquiv_symm_apply]
  dsimp only [φ]
  simp only [Companion.comp_loose, Companion.comp_unit, Companion.comp_counit,
    CategoryTheory.Bicategory.rightAdjointSquare.vcomp,
    LooseBicat.associator_inv, LooseBicat.associator_hom, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    LooseBicat.hom_comp_def]
  rw [← vcomp_vcomp_globular (α := associatorInv m G₁.loose G₂.loose)
      (β := hcomp φ₁ (cellId G₂.loose))
      (γ := vcomp (associator F₁.loose n G₂.loose)
        (vcomp (hcomp (cellId F₁.loose) φ₂) (associatorInv F₁.loose F₂.loose p) _ _) _ _),
    ← vcomp_vcomp_globular (α := vcomp (rightUnitorInv m) _
        (Category.id_comp (𝟙 a)) (Category.id_comp (g₁ ≫ g₂)))]
  conv_lhs =>
    arg 1; arg 1
    rw [← vcomp_vcomp_globular (β := associator F₁.loose n G₂.loose)]
    arg 1
    rw [← vcomp_vcomp_globular (β := associatorInv m G₁.loose G₂.loose)
        (γ := hcomp φ₁ (cellId G₂.loose))]
  conv_lhs => arg 1; arg 1; arg 1; exact slideEquiv_symm_vcomp_top F₁ G₁ G₂ m n φ₁
  rw [vcomp_globular_vcomp (β := vcomp (hcomp (cellId F₁.loose) φ₂) _ _ _),
    vcomp_vcomp_globular (β := vcomp (vcomp (hcomp (cellId F₁.loose) φ₂) _ _ _) _ _ _)
      (γ := leftUnitor p)]
  conv_lhs =>
    arg 2
    arg 1
    rw [vcomp_globular_vcomp (α := hcomp (cellId F₁.loose) φ₂)
        (β := associatorInv F₁.loose F₂.loose p)]
  conv_lhs =>
    arg 2
    rw [vcomp_vcomp_globular (α := hcomp (cellId F₁.loose) φ₂)]
    arg 2; exact slideEquiv_symm_vcomp_bot F₁ F₂ p
  exact slideEquiv_symm_vcomp_step F₁ F₂ G₁ G₂ φ₁ φ₂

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

private theorem slideEquiv_symm_hcomp_top {a b c c' : D} {h : c ⟶ c'}
    (H : Companion h) (m₁ : Loose a b) (m₂ : Loose b c) :
    vcomp
        (vcomp (rightUnitorInv (m₁ ⊙ m₂)) (hcomp (cellId (m₁ ⊙ m₂)) H.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp h))
        (associator m₁ m₂ H.loose) (Category.comp_id (𝟙 a)) (Category.comp_id h) =
      vcomp (hcomp (cellId m₁) (rightUnitorInv m₂))
        (hcomp (cellId m₁) (hcomp (cellId m₂) H.unit))
        (Category.id_comp (𝟙 a)) (Category.id_comp h) := by
  rw [← PseudoDoubleCategory.hcomp_cellId m₁ m₂,
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (m₁ ⊙ m₂)) _ (associator m₁ m₂ H.loose)
      (f₁₂ := 𝟙 a) (g₁₂ := h) (f₂₃ := 𝟙 a) (g₂₃ := h),
    PseudoDoubleCategory.associator_naturality (cellId m₁) (cellId m₂) H.unit,
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (m₁ ⊙ m₂)) (associator m₁ m₂ (looseId c)) _
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 c) (f₂₃ := 𝟙 a) (g₂₃ := h)]
  have hcoh :
      vcomp (rightUnitorInv (m₁ ⊙ m₂)) (associator m₁ m₂ (looseId c))
        (Category.id_comp _) (Category.id_comp _) = hcomp (cellId m₁) (rightUnitorInv m₂) := by
    let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
    let m₁' : a' ⟶ b' := m₁; let m₂' : b' ⟶ c' := m₂
    have hb : (CategoryTheory.Bicategory.rightUnitor (m₁' ≫ m₂')).inv ≫
        (CategoryTheory.Bicategory.associator m₁' m₂' (𝟙 c')).hom =
        CategoryTheory.Bicategory.whiskerLeft m₁'
          (CategoryTheory.Bicategory.rightUnitor m₂').inv := by bicategory
    dsimp only [a', b', c', m₁', m₂', Quiver.Hom, CategoryStruct.comp, CategoryStruct.id,
      Bicategory.homCategory, LooseHom.category, Bicategory.toCategoryStruct,
      LooseBicat.categoryStruct] at hb
    simpa only [LooseBicat.rightUnitor_inv, LooseBicat.associator_hom, LooseBicat.whiskerLeft_def,
      Globular.comp_def, Globular.whiskerLeft_def] using hb
  rw [hcoh]

private theorem slideEquiv_symm_hcomp_bot {a a' b' c' : D} {f : a ⟶ a'}
    (F : Companion f) (n₁ : Loose a' b') (n₂ : Loose b' c') :
    vcomp (associator F.loose n₁ n₂)
        (vcomp (hcomp F.counit (cellId (n₁ ⊙ n₂))) (leftUnitor (n₁ ⊙ n₂))
          (Category.comp_id f) (Category.comp_id (𝟙 c')))
        (Category.id_comp f) (Category.id_comp (𝟙 c')) =
      vcomp (hcomp (hcomp F.counit (cellId n₁)) (cellId n₂))
        (hcomp (leftUnitor n₁) (cellId n₂))
        (Category.comp_id f) (Category.comp_id (𝟙 c')) := by
  rw [← PseudoDoubleCategory.vcomp_assoc (associator F.loose n₁ n₂) _ (leftUnitor (n₁ ⊙ n₂))
      (f₁₂ := f) (g₁₂ := 𝟙 c'),
    ← PseudoDoubleCategory.hcomp_cellId n₁ n₂,
    ← PseudoDoubleCategory.associator_naturality F.counit (cellId n₁) (cellId n₂),
    vcomp_globular_vcomp (α := hcomp (hcomp F.counit (cellId n₁)) (cellId n₂))
      (β := associator (looseId a') n₁ n₂) (γ := leftUnitor (n₁ ⊙ n₂))]
  have hcoh :
      vcomp (associator (looseId a') n₁ n₂) (leftUnitor (n₁ ⊙ n₂))
        (Category.id_comp _) (Category.id_comp _) = hcomp (leftUnitor n₁) (cellId n₂) := by
    let a'' : LooseBicat D := ⟨a'⟩; let b'' : LooseBicat D := ⟨b'⟩; let c'' : LooseBicat D := ⟨c'⟩
    let n₁' : a'' ⟶ b'' := n₁; let n₂' : b'' ⟶ c'' := n₂
    have hb : (CategoryTheory.Bicategory.associator (𝟙 a'') n₁' n₂').hom ≫
        (CategoryTheory.Bicategory.leftUnitor (n₁' ≫ n₂')).hom =
        CategoryTheory.Bicategory.whiskerRight
          (CategoryTheory.Bicategory.leftUnitor n₁').hom n₂' := by bicategory
    dsimp only [a'', b'', c'', n₁', n₂', Quiver.Hom, CategoryStruct.comp, CategoryStruct.id,
      Bicategory.homCategory, LooseHom.category, Bicategory.toCategoryStruct,
      LooseBicat.categoryStruct] at hb
    simpa only [LooseBicat.leftUnitor_hom, LooseBicat.associator_hom, LooseBicat.whiskerRight_def,
      Globular.comp_def, Globular.whiskerRight_def] using hb
  rw [hcoh]

private theorem slideEquiv_symm_hcomp_mid_assoc1 {a b b' c' : D} {g : b ⟶ b'}
    (G : Companion g) (m₁ : Loose a b) (n₂ : Loose b' c') :
    hcomp (hcomp (cellId m₁) G.unit) (hcomp G.counit (cellId n₂)) =
      vcomp (associator m₁ (looseId b) (G.loose ⊙ n₂))
        (vcomp (hcomp (cellId m₁) (hcomp G.unit (hcomp G.counit (cellId n₂))))
          (associatorInv m₁ G.loose (looseId b' ⊙ n₂))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c')))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c')) := by
  rw [← PseudoDoubleCategory.vcomp_id
      (hcomp (hcomp (cellId m₁) G.unit) (hcomp G.counit (cellId n₂))),
    ← PseudoDoubleCategory.associator_vcomp_inv m₁ G.loose (looseId b' ⊙ n₂),
    ← PseudoDoubleCategory.vcomp_assoc _ (associator m₁ G.loose (looseId b' ⊙ n₂))
      (associatorInv m₁ G.loose (looseId b' ⊙ n₂))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 c') (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 c'),
    PseudoDoubleCategory.associator_naturality (cellId m₁) G.unit
      (hcomp G.counit (cellId n₂)),
    PseudoDoubleCategory.vcomp_assoc (associator m₁ (looseId b) (G.loose ⊙ n₂))
      (hcomp (cellId m₁) (hcomp G.unit (hcomp G.counit (cellId n₂))))
      (associatorInv m₁ G.loose (looseId b' ⊙ n₂))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 c') (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 c')]

private theorem slideEquiv_symm_hcomp_mid_assoc2 {b b' c' : D} {g : b ⟶ b'}
    (G : Companion g) (n₂ : Loose b' c') :
    hcomp G.unit (hcomp G.counit (cellId n₂)) =
      vcomp (associatorInv (looseId b) G.loose n₂)
        (vcomp (hcomp (hcomp G.unit G.counit) (cellId n₂))
          (associator G.loose (looseId b') n₂)
          (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 c')))
        (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 c')) := by
  rw [← PseudoDoubleCategory.vcomp_id (hcomp G.unit (hcomp G.counit (cellId n₂))),
    ← PseudoDoubleCategory.associatorInv_vcomp G.loose (looseId b') n₂,
    ← PseudoDoubleCategory.vcomp_assoc _ (associatorInv G.loose (looseId b') n₂)
      (associator G.loose (looseId b') n₂)
      (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 c') (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 c'),
    PseudoDoubleCategory.associatorInv_naturality G.unit G.counit (cellId n₂),
    PseudoDoubleCategory.vcomp_assoc (associatorInv (looseId b) G.loose n₂)
      (hcomp (hcomp G.unit G.counit) (cellId n₂))
      (associator G.loose (looseId b') n₂)
      (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 c') (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 c')]

private theorem slideEquiv_symm_hcomp_mid {a b b' c' : D} {g : b ⟶ b'}
    (G : Companion g) (m₁ : Loose a b) (n₂ : Loose b' c') :
    vcomp
        (hcomp (rightUnitorInv m₁) (cellId (G.loose ⊙ n₂)))
        (vcomp
          (hcomp (hcomp (cellId m₁) G.unit) (hcomp G.counit (cellId n₂)))
          (hcomp (cellId (m₁ ⊙ G.loose)) (leftUnitor n₂))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c')))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c')) =
      associatorInv m₁ G.loose n₂ := by
  rw [slideEquiv_symm_hcomp_mid_assoc1, slideEquiv_symm_hcomp_mid_assoc2, G.hcomp_unit_counit]
  let a' : LooseBicat D := ⟨a⟩; let b'' : LooseBicat D := ⟨b⟩
  let b''' : LooseBicat D := ⟨b'⟩; let c'' : LooseBicat D := ⟨c'⟩
  let m₁' : a' ⟶ b'' := m₁; let G' : b'' ⟶ b''' := G.loose; let n₂' : b''' ⟶ c'' := n₂
  have hb :
      CategoryTheory.Bicategory.whiskerRight (CategoryTheory.Bicategory.rightUnitor m₁').inv
          (G' ≫ n₂') ≫
        ((CategoryTheory.Bicategory.associator m₁' (𝟙 b'') (G' ≫ n₂')).hom ≫
          (CategoryTheory.Bicategory.whiskerLeft m₁'
            ((CategoryTheory.Bicategory.associator (𝟙 b'') G' n₂').inv ≫
              (CategoryTheory.Bicategory.whiskerRight
                ((CategoryTheory.Bicategory.leftUnitor G').hom ≫
                  (CategoryTheory.Bicategory.rightUnitor G').inv) n₂' ≫
                (CategoryTheory.Bicategory.associator G' (𝟙 b''') n₂').hom)) ≫
            (CategoryTheory.Bicategory.associator m₁' G' (𝟙 b''' ≫ n₂')).inv)) ≫
        CategoryTheory.Bicategory.whiskerLeft (m₁' ≫ G')
          (CategoryTheory.Bicategory.leftUnitor n₂').hom =
      (CategoryTheory.Bicategory.associator m₁' G' n₂').inv := by bicategory
  dsimp only [a', b'', b''', c'', m₁', G', n₂', Quiver.Hom, CategoryStruct.comp, CategoryStruct.id,
    Bicategory.homCategory, LooseHom.category, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct] at hb
  simpa only [LooseBicat.rightUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.leftUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.comp_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def, LooseBicat.comp₂_def] using hb

private theorem slideEquiv_symm_hcomp_step {a b c a' b' c' : D}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Companion h)
    {m₁ : Loose a b} {m₂ : Loose b c} {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    (φ₁ : Globular (m₁ ⊙ G.loose) (F.loose ⊙ n₁))
    (φ₂ : Globular (m₂ ⊙ H.loose) (G.loose ⊙ n₂)) :
    vcomp
        (vcomp
          (hcomp (cellId m₁)
            (vcomp (vcomp (rightUnitorInv m₂) (hcomp (cellId m₂) H.unit)
                (Category.id_comp (𝟙 b)) (Category.id_comp h))
              φ₂ (Category.comp_id (𝟙 b)) (Category.comp_id h)))
          (associatorInv m₁ G.loose n₂) (Category.comp_id (𝟙 a)) (Category.comp_id h))
        (hcomp
          (vcomp φ₁
            (vcomp (hcomp F.counit (cellId n₁)) (leftUnitor n₁)
              (Category.comp_id f) (Category.comp_id (𝟙 b')))
            (Category.id_comp f) (Category.id_comp (𝟙 b')))
          (cellId n₂))
        (Category.id_comp f) (Category.comp_id h) =
      hcomp ((slideEquiv F G m₁ n₁).symm φ₁) ((slideEquiv G H m₂ n₂).symm φ₂) := by
  let top₂ := vcomp (vcomp (rightUnitorInv m₂) (hcomp (cellId m₂) H.unit)
    (Category.id_comp (𝟙 b)) (Category.id_comp h)) φ₂
    (Category.comp_id (𝟙 b)) (Category.comp_id h)
  let bot₁ := vcomp φ₁ (vcomp (hcomp F.counit (cellId n₁)) (leftUnitor n₁)
    (Category.comp_id f) (Category.comp_id (𝟙 b'))) (Category.id_comp f) (Category.id_comp (𝟙 b'))
  rw [← slideEquiv_symm_hcomp_mid G m₁ n₂,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m₁) top₂)
      (hcomp (rightUnitorInv m₁) (cellId (G.loose ⊙ n₂))) _
      (f₁₂ := 𝟙 a) (g₁₂ := h) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 c'),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a))
      (hg := Category.id_comp (𝟙 b)) (hh := Category.comp_id h),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.vcomp_assoc (hcomp (rightUnitorInv m₁) top₂) _
      (hcomp bot₁ (cellId n₂)) (f₁₂ := 𝟙 a) (g₁₂ := h) (f₂₃ := f) (g₂₃ := 𝟙 c'),
    PseudoDoubleCategory.vcomp_assoc
      (hcomp (hcomp (cellId m₁) G.unit) (hcomp G.counit (cellId n₂)))
      (hcomp (cellId (m₁ ⊙ G.loose)) (leftUnitor n₂))
      (hcomp bot₁ (cellId n₂)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 c') (f₂₃ := f) (g₂₃ := 𝟙 c'),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
      (hg := Category.id_comp (𝟙 b')) (hh := Category.id_comp (𝟙 c')),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
      (hg := Category.comp_id g) (hh := Category.comp_id (𝟙 c')),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
      (hg := Category.id_comp g) (hh := Category.comp_id h),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m₁) (hcomp (cellId m₁) G.unit) bot₁
      (f₁₂ := 𝟙 a) (g₁₂ := g),
    ← PseudoDoubleCategory.vcomp_assoc top₂ (hcomp G.counit (cellId n₂)) (leftUnitor n₂)
      (f₁₂ := g) (g₁₂ := h)]
  dsimp only [top₂, bot₁]
  simp only [slideEquiv_symm_apply]
  congr 1
  rw [← PseudoDoubleCategory.vcomp_assoc φ₁ (hcomp F.counit (cellId n₁)) (leftUnitor n₁)
      (f₁₂ := f) (g₁₂ := 𝟙 b'),
    ← PseudoDoubleCategory.vcomp_assoc (vcomp (rightUnitorInv m₁) (hcomp (cellId m₁) G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g))
      (vcomp φ₁ (hcomp F.counit (cellId n₁)) (Category.id_comp f) (Category.comp_id (𝟙 b')))
      (leftUnitor n₁) (f₁₂ := f) (g₁₂ := g),
    ← PseudoDoubleCategory.vcomp_assoc (vcomp (rightUnitorInv m₁) (hcomp (cellId m₁) G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g))
      φ₁ (hcomp F.counit (cellId n₁)) (f₁₂ := 𝟙 a) (g₁₂ := g)]

private theorem slideEquiv_symm_hcomp_reassoc {a b c a' b' c' : D}
    {f : a ⟶ a'} {h : c ⟶ c'}
    (F : Companion f) (G_loose : Loose b b') (H : Companion h)
    {m₁ : Loose a b} {m₂ : Loose b c} {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    (φ₁ : Globular (m₁ ⊙ G_loose) (F.loose ⊙ n₁))
    (φ₂ : Globular (m₂ ⊙ H.loose) (G_loose ⊙ n₂)) :
    vcomp
        (vcomp (rightUnitorInv (m₁ ⊙ m₂)) (hcomp (cellId (m₁ ⊙ m₂)) H.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp h))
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
        (vcomp (hcomp (cellId m₁)
            (vcomp (vcomp (rightUnitorInv m₂) (hcomp (cellId m₂) H.unit)
                (Category.id_comp (𝟙 b)) (Category.id_comp h))
              φ₂ (Category.comp_id (𝟙 b)) (Category.comp_id h)))
          (associatorInv m₁ G_loose n₂) (Category.comp_id (𝟙 a)) (Category.comp_id h))
        (vcomp (hcomp φ₁ (cellId n₂)) (associator F.loose n₁ n₂)
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c')))
        (Category.comp_id (𝟙 a)) (Category.comp_id h) := by
  conv_lhs =>
    arg 2; arg 2
    rw [← vcomp_vcomp_globular (α := hcomp (cellId m₁) φ₂)
      (β := associatorInv m₁ G_loose n₂)]
  conv_lhs =>
    arg 2
    rw [← vcomp_vcomp_globular (α := associator m₁ m₂ H.loose)]
  rw [← vcomp_vcomp_globular (β := vcomp (associator m₁ m₂ H.loose)
        (vcomp (hcomp (cellId m₁) φ₂) (associatorInv m₁ G_loose n₂) _ _) _ _),
    ← vcomp_vcomp_globular (β := associator m₁ m₂ H.loose)
      (γ := vcomp (hcomp (cellId m₁) φ₂) (associatorInv m₁ G_loose n₂) _ _),
    ← vcomp_vcomp_globular (α := vcomp (vcomp (rightUnitorInv (m₁ ⊙ m₂))
        (hcomp (cellId (m₁ ⊙ m₂)) H.unit) (Category.id_comp (𝟙 a)) (Category.id_comp h))
        (associator m₁ m₂ H.loose) (Category.comp_id (𝟙 a)) (Category.comp_id h))
      (β := hcomp (cellId m₁) φ₂) (γ := associatorInv m₁ G_loose n₂)]
  conv_lhs =>
    arg 1; arg 1; arg 1
    rw [slideEquiv_symm_hcomp_top H m₁ m₂]
  rw [PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m₁) (rightUnitorInv m₂))
      (hcomp (cellId m₁) (hcomp (cellId m₂) H.unit)) (hcomp (cellId m₁) φ₂)
      (f₁₂ := 𝟙 a) (g₁₂ := h) (f₂₃ := 𝟙 a) (g₂₃ := h),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a))
      (hg := Category.id_comp (𝟙 b)) (hh := Category.comp_id h),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a))
      (hg := Category.comp_id (𝟙 b)) (hh := Category.id_comp h),
    PseudoDoubleCategory.id_vcomp]
  conv_lhs =>
    arg 1; arg 1; arg 2
    rw [← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m₂) (hcomp (cellId m₂) H.unit) φ₂
        (f₁₂ := 𝟙 b) (g₁₂ := h)]

private theorem slideEquiv_symm_hcomp {a b c a' b' c' : D}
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
  let φ : Globular ((m₁ ⊙ m₂) ⊙ H.loose) (F.loose ⊙ (n₁ ⊙ n₂)) :=
    CategoryTheory.Bicategory.rightAdjointSquare.hcomp
      (a := (⟨c⟩ : LooseBicat D)) (b := ⟨b⟩) (c := ⟨a⟩) (d := ⟨c'⟩) (e := ⟨b'⟩) (f := ⟨a'⟩)
      (r₁ := m₂) (g := H.loose) (h := G.loose) (r₂ := n₂)
      (r₃ := m₁) (k := F.loose) (r₄ := n₁) φ₂ φ₁
  change (slideEquiv F H (m₁ ⊙ m₂) (n₁ ⊙ n₂)).symm φ = _
  rw [slideEquiv_symm_apply]
  dsimp only [φ]
  simp only [CategoryTheory.Bicategory.rightAdjointSquare.hcomp,
    LooseBicat.associator_inv, LooseBicat.associator_hom, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    LooseBicat.hom_comp_def]
  conv_lhs =>
    arg 1; arg 1
    exact slideEquiv_symm_hcomp_reassoc F G.loose H φ₁ φ₂
  rw [PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp (cellId m₁) _) (associatorInv m₁ G.loose n₂)
        (Category.comp_id (𝟙 a)) (Category.comp_id h))
      (vcomp (hcomp φ₁ (cellId n₂)) (associator F.loose n₁ n₂) _ _)
      (hcomp F.counit (cellId (n₁ ⊙ n₂))) (f₁₂ := 𝟙 a) (g₁₂ := h) (f₂₃ := f) (g₂₃ := 𝟙 c'),
    PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp (cellId m₁) _) (associatorInv m₁ G.loose n₂)
        (Category.comp_id (𝟙 a)) (Category.comp_id h))
      _ (leftUnitor (n₁ ⊙ n₂)) (f₁₂ := f) (g₁₂ := h) (f₂₃ := f) (g₂₃ := 𝟙 c')]
  conv_lhs =>
    arg 2
    rw [globular_vcomp_vcomp (α := hcomp φ₁ (cellId n₂)) (β := associator F.loose n₁ n₂),
      PseudoDoubleCategory.vcomp_assoc (hcomp φ₁ (cellId n₂)) _ (leftUnitor (n₁ ⊙ n₂))
        (f₁₂ := f) (g₁₂ := 𝟙 c') (f₂₃ := f) (g₂₃ := 𝟙 c')]
    arg 2
    rw [PseudoDoubleCategory.vcomp_assoc (associator F.loose n₁ n₂)
        (hcomp F.counit (cellId (n₁ ⊙ n₂))) (leftUnitor (n₁ ⊙ n₂))
        (f₁₂ := f) (g₁₂ := 𝟙 c') (f₂₃ := f) (g₂₃ := 𝟙 c') (f₁₂₃ := f) (g₁₂₃ := 𝟙 c'),
      slideEquiv_symm_hcomp_bot F n₁ n₂,
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id f)
        (hg := Category.comp_id (𝟙 b')) (hh := Category.id_comp (𝟙 c')),
      PseudoDoubleCategory.vcomp_id]
  conv_lhs =>
    arg 2
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
        (hg := Category.id_comp (𝟙 b')) (hh := Category.id_comp (𝟙 c')),
      PseudoDoubleCategory.vcomp_id]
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
