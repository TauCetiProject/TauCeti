/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Bimodules on splittings of idempotent bimodule endomorphisms

Let `B` be a bimodule over monoid objects `P` and `R` of a monoidal category, with actions
`λ : P ⊗ B ⟶ B` and `ρ : B ⊗ R ⟶ B`, and let `e : B ⟶ B` be a morphism of bimodules. A splitting
`r : B ⟶ W`, `s : W ⟶ B` of `e`, that is `r ≫ s = e` and `s ≫ r = 𝟙 W` in diagrammatic order,
makes `W` a bimodule, with actions `r(λ)(1 ⊗ s)` and `r(ρ)(s ⊗ 1)`, and then `r` and `s` are
morphisms of bimodules. So the category of bimodules is idempotent complete wherever the
ambient category is.

This is how a relative tensor product is formed from the range of a projector onto balanced
tensors, and how a self-adjoint idempotent bimodule intertwiner is split in a category of
bimodules between Q-systems.

## Main definitions

* `Bimod.ofSplitting B e r s hsr hrs`: the bimodule structure on a splitting of a bimodule
  endomorphism `e`.
* `Bimod.ofSplittingπ`, `Bimod.ofSplittingι`: the retraction `r` and the section `s` as morphisms of
  bimodules.
-/

public section

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P R : Mon C}
variable (B : Bimod P R) (e : B ⟶ B) {W : C} (r : B.X ⟶ W) (s : W ⟶ B.X)

section Lemmas

variable {B e r s}

/-- A section of a splitting of `e` is fixed by `e`. -/
private theorem comp_hom_of_splitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) :
    s ≫ e.hom = s := by
  rw [← hrs, reassoc_of% hsr]

/-- A retraction of a splitting of `e` absorbs `e`. -/
private theorem hom_comp_of_splitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) :
    e.hom ≫ r = r := by
  rw [← hrs, Category.assoc, hsr, Category.comp_id]

/-- The left action on a splitting is associative. -/
private theorem left_assoc_of_splitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) :
    μ[P.X] ▷ W ≫ P.X ◁ s ≫ B.actLeft ≫ r =
      (α_ P.X P.X W).hom ≫ P.X ◁ (P.X ◁ s ≫ B.actLeft ≫ r) ≫ P.X ◁ s ≫ B.actLeft ≫ r := by
  have h : P.X ◁ (B.actLeft ≫ r) ≫ P.X ◁ s ≫ B.actLeft ≫ r = P.X ◁ B.actLeft ≫ B.actLeft ≫ r := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hrs,
      MonoidalCategory.whiskerLeft_comp_assoc, ← Hom.left_act_hom_assoc,
      hom_comp_of_splitting hsr hrs]
  rw [← whisker_exchange_assoc, Bimod.left_assoc_assoc, MonoidalCategory.whiskerLeft_comp_assoc, h,
    associator_naturality_right_assoc]

/-- The right action on a splitting is associative. -/
private theorem right_assoc_of_splitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) :
    W ◁ μ[R.X] ≫ s ▷ R.X ≫ B.actRight ≫ r =
      (α_ W R.X R.X).inv ≫ (s ▷ R.X ≫ B.actRight ≫ r) ▷ R.X ≫ s ▷ R.X ≫ B.actRight ≫ r := by
  have h :
      (B.actRight ≫ r) ▷ R.X ≫ s ▷ R.X ≫ B.actRight ≫ r = B.actRight ▷ R.X ≫ B.actRight ≫ r := by
    rw [← comp_whiskerRight_assoc, Category.assoc, hrs, comp_whiskerRight_assoc,
      ← Hom.right_act_hom_assoc, hom_comp_of_splitting hsr hrs]
  rw [whisker_exchange_assoc, Bimod.right_assoc_assoc, comp_whiskerRight_assoc, h,
    associator_inv_naturality_left_assoc]

/-- The actions on a splitting commute. -/
private theorem middle_assoc_of_splitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) :
    (P.X ◁ s ≫ B.actLeft ≫ r) ▷ R.X ≫ s ▷ R.X ≫ B.actRight ≫ r =
      (α_ P.X W R.X).hom ≫ P.X ◁ (s ▷ R.X ≫ B.actRight ≫ r) ≫ P.X ◁ s ≫ B.actLeft ≫ r := by
  have hl : r ▷ R.X ≫ s ▷ R.X ≫ B.actRight ≫ r = B.actRight ≫ r := by
    rw [← comp_whiskerRight_assoc, hrs, ← Hom.right_act_hom_assoc, hom_comp_of_splitting hsr hrs]
  have hr : P.X ◁ r ≫ P.X ◁ s ≫ B.actLeft ≫ r = B.actLeft ≫ r := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hrs, ← Hom.left_act_hom_assoc,
      hom_comp_of_splitting hsr hrs]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hl, hr, Bimod.middle_assoc_assoc, associator_naturality_middle_assoc]

end Lemmas

/-- The bimodule structure on a splitting `r ≫ s = e`, `s ≫ r = 𝟙 W` of a bimodule endomorphism
`e : B ⟶ B`, with left action `r(λ)(1 ⊗ s)` and right action `r(ρ)(s ⊗ 1)`. Then `r` and `s` are
morphisms of bimodules (`Bimod.ofSplittingπ`, `Bimod.ofSplittingι`). -/
@[expose, implicit_reducible, simps X actLeft actRight]
def ofSplitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) : Bimod P R where
  X := W
  actLeft := P.X ◁ s ≫ B.actLeft ≫ r
  one_actLeft := by
    rw [← whisker_exchange_assoc, Bimod.one_actLeft_assoc, leftUnitor_naturality_assoc, hsr,
      Category.comp_id]
  -- The proofs refer to private lemmas from tactic blocks, which an exposed body allows.
  left_assoc := by exact left_assoc_of_splitting hsr hrs
  actRight := s ▷ R.X ≫ B.actRight ≫ r
  actRight_one := by
    rw [whisker_exchange_assoc, Bimod.actRight_one_assoc, rightUnitor_naturality_assoc, hsr,
      Category.comp_id]
  right_assoc := by exact right_assoc_of_splitting hsr hrs
  middle_assoc := by exact middle_assoc_of_splitting hsr hrs

variable {B e r s} (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom)

/-- The retraction `r` of a splitting of a bimodule endomorphism, as a morphism of bimodules. -/
def ofSplittingπ : B ⟶ B.ofSplitting e r s hsr hrs where
  hom := r
  left_act_hom := by
    dsimp only [ofSplitting_actLeft]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hrs,
      ← Hom.left_act_hom_assoc, hom_comp_of_splitting hsr hrs]
  right_act_hom := by
    dsimp only [ofSplitting_actRight]
    rw [← comp_whiskerRight_assoc, hrs, ← Hom.right_act_hom_assoc,
      hom_comp_of_splitting hsr hrs]

/-- The underlying morphism of `Bimod.ofSplittingπ` is the retraction `r`. -/
@[simp]
theorem ofSplittingπ_hom : (ofSplittingπ hsr hrs).hom = r := (rfl)

/-- The section `s` of a splitting of a bimodule endomorphism, as a morphism of bimodules. -/
def ofSplittingι : B.ofSplitting e r s hsr hrs ⟶ B where
  hom := s
  left_act_hom := by
    dsimp only [ofSplitting_actLeft]
    rw [Category.assoc, Category.assoc, hrs, Hom.left_act_hom,
      ← MonoidalCategory.whiskerLeft_comp_assoc, comp_hom_of_splitting hsr hrs]
  right_act_hom := by
    dsimp only [ofSplitting_actRight]
    rw [Category.assoc, Category.assoc, hrs, Hom.right_act_hom,
      ← comp_whiskerRight_assoc, comp_hom_of_splitting hsr hrs]

/-- The underlying morphism of `Bimod.ofSplittingι` is the section `s`. -/
@[simp]
theorem ofSplittingι_hom : (ofSplittingι hsr hrs).hom = s := (rfl)

/-- The section followed by the retraction of a splitting is the identity. -/
@[reassoc (attr := simp)]
theorem ofSplittingι_comp_ofSplittingπ : ofSplittingι hsr hrs ≫ ofSplittingπ hsr hrs = 𝟙 _ :=
  Bimod.hom_ext _ _ hsr

/-- The retraction followed by the section of a splitting of `e` is `e`. -/
@[reassoc (attr := simp)]
theorem ofSplittingπ_comp_ofSplittingι : ofSplittingπ hsr hrs ≫ ofSplittingι hsr hrs = e :=
  Bimod.hom_ext _ _ hrs

end Bimod
