/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Bimodules induced along jointly monic families

Let `M j` be a family of `P`-`R`-bimodules in a monoidal category, `X` an object, and
`p j : X ⟶ M j` a jointly monic family of morphisms. Morphisms `l : P ⊗ X ⟶ X` and `r : X ⊗ R ⟶ X`
which are compatible with the actions on the `M j` along the `p j` make `X` a bimodule
(`Bimod.ofJointlyMono`), and then the `p j` are morphisms of bimodules (`Bimod.ofJointlyMonoπ`). The
axioms hold because they hold after composition with every `p j`.

Examples are the bimodule on a biproduct of the underlying objects of a finite family of bimodules,
with its projections (`TauCeti.CategoryTheory.Monoidal.Bimod.Biproduct`), and the bimodule on a
splitting of an idempotent, with the section alone
(`TauCeti.CategoryTheory.Monoidal.Bimod.Splitting`). The corresponding construction for one-sided
actions is `TauCeti.CategoryTheory.ModObj.ofJointlyMono`.
-/

public section

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P R : Mon C}
variable {ι : Sort*} {M : ι → Bimod P R} {X : C} (p : ∀ j, X ⟶ (M j).X)
  (hp : ∀ {Z : C} {f g : Z ⟶ X}, (∀ j, f ≫ p j = g ≫ p j) → f = g)
  (l : P.X ⊗ X ⟶ X) (r : X ⊗ R.X ⟶ X)
  (hl : ∀ j, l ≫ p j = P.X ◁ p j ≫ (M j).actLeft)
  (hr : ∀ j, r ≫ p j = p j ▷ R.X ≫ (M j).actRight)

/-- **The bimodule induced along a jointly monic family.** Let `p j : X ⟶ M j` be a jointly monic
family of morphisms into bimodules, and let `l : P ⊗ X ⟶ X` and `r : X ⊗ R ⟶ X` be compatible with
the actions on each `M j`. Then `l` and `r` make `X` a bimodule, and each `p j` is a morphism of
bimodules (`Bimod.ofJointlyMonoπ`). -/
@[expose, implicit_reducible, simps X actLeft actRight]
def ofJointlyMono : Bimod P R where
  X := X
  actLeft := l
  one_actLeft := hp fun j ↦ by
    rw [Category.assoc, hl, ← whisker_exchange_assoc, Bimod.one_actLeft, leftUnitor_naturality]
  left_assoc := hp fun j ↦ by
    simp only [Category.assoc, hl]
    rw [← whisker_exchange_assoc, Bimod.left_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hl,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_right_assoc]
  actRight := r
  actRight_one := hp fun j ↦ by
    rw [Category.assoc, hr, whisker_exchange_assoc, Bimod.actRight_one, rightUnitor_naturality]
  right_assoc := hp fun j ↦ by
    simp only [Category.assoc, hr]
    rw [whisker_exchange_assoc, Bimod.right_assoc, ← comp_whiskerRight_assoc, hr,
      comp_whiskerRight_assoc, associator_inv_naturality_left_assoc]
  middle_assoc := hp fun j ↦ by
    simp only [Category.assoc, hl, hr]
    rw [← comp_whiskerRight_assoc, hl, ← MonoidalCategory.whiskerLeft_comp_assoc, hr]
    simp [Bimod.middle_assoc]

/-- The members of the jointly monic family, as morphisms of bimodules out of the induced
bimodule. -/
def ofJointlyMonoπ (j : ι) : ofJointlyMono p hp l r hl hr ⟶ M j where
  hom := p j
  left_act_hom := hl j
  right_act_hom := hr j

/-- The underlying morphism of `Bimod.ofJointlyMonoπ` is the given one. -/
@[simp]
theorem ofJointlyMonoπ_hom (j : ι) : (ofJointlyMonoπ p hp l r hl hr j).hom = p j := (rfl)

end Bimod
