/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Reassociation of five loose arrows

The associators of a pseudo double category identify an outer composite around a three-arrow
composite with three consecutive strips. Naturality holds for arbitrary framed cells, so this
identification can be used with restriction and extension cells as well as globular cells.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace PseudoDoubleCategory

/-- Reassociate five loose arrows from an outer composite around three arrows to three strips.
This is the composite of two inverse associators and one forward associator. -/
def reassocFiveIso {a₀ a₁ a₂ a₃ a₄ a₅ : D}
    (l₀ : Loose a₀ a₁) (l₁ : Loose a₁ a₂) (l₂ : Loose a₂ a₃)
    (l₃ : Loose a₃ a₄) (l₄ : Loose a₄ a₅) :
    GlobularIso ((l₀ ⊙ ((l₁ ⊙ l₂) ⊙ l₃)) ⊙ l₄)
      (((l₀ ⊙ l₁) ⊙ l₂) ⊙ (l₃ ⊙ l₄)) :=
  (((associatorIso l₀ (l₁ ⊙ l₂) l₃).symm.hcomp (CellIso.refl l₄)).trans
    (e₁'' := Iso.refl a₀) (e₂'' := Iso.refl a₅)
    (associatorIso (l₀ ⊙ (l₁ ⊙ l₂)) l₃ l₄)).trans
      ((associatorIso l₀ l₁ l₂).symm.hcomp (CellIso.refl (l₃ ⊙ l₄)))

theorem reassocFiveIso_hom {a₀ a₁ a₂ a₃ a₄ a₅ : D}
    (l₀ : Loose a₀ a₁) (l₁ : Loose a₁ a₂) (l₂ : Loose a₂ a₃)
    (l₃ : Loose a₃ a₄) (l₄ : Loose a₄ a₅) :
    (reassocFiveIso l₀ l₁ l₂ l₃ l₄).hom =
      vcomp (vcomp (hcomp (associatorInv l₀ (l₁ ⊙ l₂) l₃) (cellId l₄))
        (associator (l₀ ⊙ (l₁ ⊙ l₂)) l₃ l₄) (Category.id_comp _) (Category.id_comp _))
        (hcomp (associatorInv l₀ l₁ l₂) (cellId (l₃ ⊙ l₄)))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [reassocFiveIso, CellIso.trans_hom, CellIso.hcomp_hom, CellIso.symm_hom,
    CellIso.refl_hom, associatorIso_hom, associatorIso_inv]

theorem reassocFiveIso_inv {a₀ a₁ a₂ a₃ a₄ a₅ : D}
    (l₀ : Loose a₀ a₁) (l₁ : Loose a₁ a₂) (l₂ : Loose a₂ a₃)
    (l₃ : Loose a₃ a₄) (l₄ : Loose a₄ a₅) :
    (reassocFiveIso l₀ l₁ l₂ l₃ l₄).inv =
      vcomp (hcomp (associator l₀ l₁ l₂) (cellId (l₃ ⊙ l₄)))
        (vcomp (associatorInv (l₀ ⊙ (l₁ ⊙ l₂)) l₃ l₄)
          (hcomp (associator l₀ (l₁ ⊙ l₂) l₃) (cellId l₄))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [reassocFiveIso, CellIso.trans_inv, CellIso.hcomp_inv, CellIso.symm_inv,
    CellIso.refl_inv, associatorIso_hom, associatorIso_inv]

/-- Reassociation of five arrows is natural with respect to arbitrary framed cells. -/
theorem reassocFiveIso_naturality
    {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : D}
    {l₀ : Loose a₀ a₁} {l₁ : Loose a₁ a₂} {l₂ : Loose a₂ a₃}
    {l₃ : Loose a₃ a₄} {l₄ : Loose a₄ a₅}
    {m₀ : Loose b₀ b₁} {m₁ : Loose b₁ b₂} {m₂ : Loose b₂ b₃}
    {m₃ : Loose b₃ b₄} {m₄ : Loose b₄ b₅}
    {f₀ : a₀ ⟶ b₀} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    {f₃ : a₃ ⟶ b₃} {f₄ : a₄ ⟶ b₄} {f₅ : a₅ ⟶ b₅}
    (α₀ : Cell l₀ m₀ f₀ f₁) (α₁ : Cell l₁ m₁ f₁ f₂)
    (α₂ : Cell l₂ m₂ f₂ f₃) (α₃ : Cell l₃ m₃ f₃ f₄) (α₄ : Cell l₄ m₄ f₄ f₅) :
    vcomp (hcomp (hcomp α₀ (hcomp (hcomp α₁ α₂) α₃)) α₄)
        (reassocFiveIso m₀ m₁ m₂ m₃ m₄).hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (reassocFiveIso l₀ l₁ l₂ l₃ l₄).hom
        (hcomp (hcomp (hcomp α₀ α₁) α₂) (hcomp α₃ α₄))
        (Category.id_comp _) (Category.id_comp _) := by
  -- Slide the first inverse associator past the five cells using interchange.
  rw [reassocFiveIso_hom, reassocFiveIso_hom,
    ← vcomp_vcomp_globular, ← vcomp_vcomp_globular,
    ← interchange (hf := Category.comp_id f₀) (hg := Category.comp_id f₄)
      (hh := Category.comp_id f₅), vcomp_id, associatorInv_naturality,
    ← id_vcomp α₄,
    interchange (hf := Category.id_comp f₀) (hg := Category.id_comp f₄)
      (hh := Category.id_comp f₅)]
  -- Move the forward associator and the final inverse associator past the remaining cells.
  rw [globular_vcomp_vcomp, associator_naturality,
    ← globular_vcomp_vcomp, globular_vcomp_vcomp,
    ← interchange (hf := Category.comp_id f₀) (hg := Category.comp_id f₃)
      (hh := Category.comp_id f₅), vcomp_id, associatorInv_naturality,
    ← id_vcomp (hcomp α₃ α₄),
    interchange (hf := Category.id_comp f₀) (hg := Category.id_comp f₃)
      (hh := Category.id_comp f₅), ← globular_vcomp_vcomp]
  simp only [id_vcomp]

end PseudoDoubleCategory

namespace TightOp

/-- Tight opposition exchanges the forward and inverse five-arrow reassociations. -/
@[simp]
theorem unop_reassocFiveIso_inv {a₀ a₁ a₂ a₃ a₄ a₅ : D}
    (l₀ : PseudoDoubleCategoryStruct.Loose a₀ a₁) (l₁ : PseudoDoubleCategoryStruct.Loose a₁ a₂)
    (l₂ : PseudoDoubleCategoryStruct.Loose a₂ a₃) (l₃ : PseudoDoubleCategoryStruct.Loose a₃ a₄)
    (l₄ : PseudoDoubleCategoryStruct.Loose a₄ a₅) :
    TightOp.Cell.unop (reassocFiveIso (TightOp.opLoose l₀) (TightOp.opLoose l₁)
        (TightOp.opLoose l₂) (TightOp.opLoose l₃) (TightOp.opLoose l₄)).inv =
      (reassocFiveIso l₀ l₁ l₂ l₃ l₄).hom := by
  simp only [reassocFiveIso_inv, reassocFiveIso_hom, TightOp.unop_vcomp,
    TightOp.unop_hcomp, TightOp.unop_associator, TightOp.unop_associatorInv,
    TightOp.unop_cellId]
  -- Normalize composite endpoints too: simp cannot traverse their semireducible opposite types.
  dsimp only [PseudoDoubleCategoryStruct.looseComp, TightOp.opLoose, TightOp.Loose.unop]

/-- Tight opposition takes the forward five-arrow reassociation to its inverse. -/
@[simp]
theorem unop_reassocFiveIso_hom {a₀ a₁ a₂ a₃ a₄ a₅ : D}
    (l₀ : PseudoDoubleCategoryStruct.Loose a₀ a₁) (l₁ : PseudoDoubleCategoryStruct.Loose a₁ a₂)
    (l₂ : PseudoDoubleCategoryStruct.Loose a₂ a₃) (l₃ : PseudoDoubleCategoryStruct.Loose a₃ a₄)
    (l₄ : PseudoDoubleCategoryStruct.Loose a₄ a₅) :
    TightOp.Cell.unop (reassocFiveIso (TightOp.opLoose l₀) (TightOp.opLoose l₁)
        (TightOp.opLoose l₂) (TightOp.opLoose l₃) (TightOp.opLoose l₄)).hom =
      (reassocFiveIso l₀ l₁ l₂ l₃ l₄).inv := by
  simp only [reassocFiveIso_hom, reassocFiveIso_inv, TightOp.unop_vcomp,
    TightOp.unop_hcomp, TightOp.unop_associator, TightOp.unop_associatorInv,
    TightOp.unop_cellId]
  -- Normalize composite endpoints too: simp cannot traverse their semireducible opposite types.
  dsimp only [PseudoDoubleCategoryStruct.looseComp, TightOp.opLoose, TightOp.Loose.unop]

end TightOp

namespace PseudoDoubleCategory

/-- Reassociation with outer units followed by the three strip unitors removes both units. -/
theorem reassocFiveIso_hom_vcomp_unitors {a b c d : D}
    (l : Loose a b) (m : Loose b c) (r : Loose c d) :
    vcomp (reassocFiveIso (looseId a) l m r (looseId d)).hom
        (hcomp (hcomp (leftUnitor l) (cellId m)) (rightUnitor r))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (rightUnitor (looseId a ⊙ ((l ⊙ m) ⊙ r))) (leftUnitor ((l ⊙ m) ⊙ r))
        (Category.id_comp _) (Category.id_comp _) := by
  let a' : LooseBicat D := ⟨a⟩
  let b' : LooseBicat D := ⟨b⟩
  let c' : LooseBicat D := ⟨c⟩
  let d' : LooseBicat D := ⟨d⟩
  let l' : a' ⟶ b' := l
  let m' : b' ⟶ c' := m
  let r' : c' ⟶ d' := r
  have h : (((α_ (𝟙 a') (l' ≫ m') r').inv ▷ (𝟙 d')) ≫
        (α_ (𝟙 a' ≫ (l' ≫ m')) r' (𝟙 d')).hom ≫
        ((α_ (𝟙 a') l' m').inv ▷ (r' ≫ 𝟙 d'))) ≫
        (((λ_ l').hom ▷ m') ▷ (r' ≫ 𝟙 d')) ≫
        ((l' ≫ m') ◁ (ρ_ r').hom) =
      (ρ_ (𝟙 a' ≫ ((l' ≫ m') ≫ r'))).hom ≫ (λ_ ((l' ≫ m') ≫ r')).hom := by
    bicategory
  rw [reassocFiveIso_hom,
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft
      (hcomp (leftUnitor l) (cellId m)) (rightUnitor r)]
  simp only [Globular.comp_def, Globular.whiskerRight_def, Globular.whiskerLeft_def]
  simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom,
    LooseBicat.associator_inv, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    a', b', c', d', l', m', r'] at h
  simp only [globular_vcomp_vcomp] at h ⊢
  -- Only the bicategory identity/composition endpoints remain definitionally identified.
  exact h

end PseudoDoubleCategory

end TauCeti
