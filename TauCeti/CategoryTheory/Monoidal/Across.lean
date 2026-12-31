/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Moving an object across a tensor product

Let `f : X ⊗ A ⟶ A ⊗ M` and `g : M ⊗ B ⟶ B ⊗ Y` be morphisms in a monoidal category. The composite
`Quiver.Hom.across f g : X ⊗ (A ⊗ B) ⟶ (A ⊗ B) ⊗ Y` moves `X` across `A` by `f` and then `M` across
`B` by `g`. For the components of a half-braiding, with `X = M = Y`, this is the component at
`A ⊗ B`, by `CategoryTheory.HalfBraiding.monoidal`. The morphisms here need not be components of a
half-braiding, so the lemmas can be used to construct one.

## Main results

* `Quiver.Hom.across_unit`, `Quiver.Hom.unit_across` and `Quiver.Hom.across_assoc`: the coherences
  for the unit object and for three factors.
* `Quiver.Hom.across_natural`: naturality in both factors.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace Quiver.Hom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The composite `X ⊗ (A ⊗ B) ⟶ (A ⊗ M) ⊗ B ⟶ (A ⊗ B) ⊗ Y` that moves `X` across `A` by `f` and
then `M` across `B` by `g`. -/
def across {X A M B Y : C} (f : X ⊗ A ⟶ A ⊗ M) (g : M ⊗ B ⟶ B ⊗ Y) : X ⊗ A ⊗ B ⟶ (A ⊗ B) ⊗ Y :=
  (α_ _ _ _).inv ≫ f ▷ B ≫ (α_ _ _ _).hom ≫ A ◁ g ≫ (α_ _ _ _).inv

/-- The composite that defines `f.across g`, as an equation for files that cannot unfold it. -/
theorem across_def {X A M B Y : C} (f : X ⊗ A ⟶ A ⊗ M) (g : M ⊗ B ⟶ B ⊗ Y) :
    f.across g = (α_ X A B).inv ≫ f ▷ B ≫ (α_ A M B).hom ≫ A ◁ g ≫ (α_ A B Y).inv :=
  (rfl)

/-- Moving across `A ⊗ 𝟙_ C` is moving across `A`. -/
theorem across_unit {X A M : C} (f : X ⊗ A ⟶ A ⊗ M) :
    f.across ((ρ_ M).hom ≫ (λ_ M).inv) = X ◁ (ρ_ A).hom ≫ f ≫ (ρ_ A).inv ▷ M := by
  simp only [across]
  monoidal

/-- Moving across `𝟙_ C ⊗ B` is moving across `B`. -/
theorem unit_across {X B Y : C} (g : X ⊗ B ⟶ B ⊗ Y) :
    ((ρ_ X).hom ≫ (λ_ X).inv).across g = X ◁ (λ_ B).hom ≫ g ≫ (λ_ B).inv ▷ Y := by
  simp only [across]
  monoidal

/-- Moving across three factors does not depend on the bracketing. -/
theorem across_assoc {X A M B N D Y : C} (f : X ⊗ A ⟶ A ⊗ M) (g : M ⊗ B ⟶ B ⊗ N)
    (h : N ⊗ D ⟶ D ⊗ Y) :
    X ◁ (α_ A B D).hom ≫ f.across (g.across h) =
      (f.across g).across h ≫ (α_ A B D).hom ▷ Y := by
  simp only [across]
  monoidal

/-- Moving across `A ⊗ B` is natural in `A` and in `B`. -/
@[reassoc]
theorem across_natural {X A A' M B B' Y : C} {f : X ⊗ A ⟶ A ⊗ M} {f' : X ⊗ A' ⟶ A' ⊗ M}
    {g : M ⊗ B ⟶ B ⊗ Y} {g' : M ⊗ B' ⟶ B' ⊗ Y} (a : A ⟶ A') (b : B ⟶ B')
    (hf : X ◁ a ≫ f' = f ≫ a ▷ M) (hg : M ◁ b ≫ g' = g ≫ b ▷ Y) :
    X ◁ (a ⊗ₘ b) ≫ f'.across g' = f.across g ≫ (a ⊗ₘ b) ▷ Y := by
  simp only [across]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ a) ▷ B ⊗≫ ((X ⊗ A') ◁ b ≫ f' ▷ B') ⊗≫ A' ◁ g' ⊗≫ 𝟙 _ := by
      rw [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ a ≫ f') ▷ B ⊗≫ A' ◁ (M ◁ b ≫ g') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ f ▷ B ⊗≫ (a ▷ (M ⊗ B) ≫ A' ◁ g) ⊗≫ A' ◁ b ▷ Y ⊗≫ 𝟙 _ := by
      rw [hf, hg]; monoidal
    _ = _ := by
      rw [← whisker_exchange, tensorHom_def]; monoidal

/-- Moving across `A ⊗ B` is natural in `B`. -/
theorem across_natural_right {X A M B B' Y : C} (f : X ⊗ A ⟶ A ⊗ M) {g : M ⊗ B ⟶ B ⊗ Y}
    {g' : M ⊗ B' ⟶ B' ⊗ Y} (b : B ⟶ B') (hg : M ◁ b ≫ g' = g ≫ b ▷ Y) :
    X ◁ A ◁ b ≫ f.across g' = f.across g ≫ (A ◁ b) ▷ Y := by
  simpa only [id_tensorHom] using
    across_natural (f := f) (f' := f) (𝟙 A) b (by simp) hg

/-- Moving across `A ⊗ B` is natural in `A`. -/
theorem across_natural_left {X A A' M B Y : C} {f : X ⊗ A ⟶ A ⊗ M} {f' : X ⊗ A' ⟶ A' ⊗ M}
    (g : M ⊗ B ⟶ B ⊗ Y) (a : A ⟶ A') (hf : X ◁ a ≫ f' = f ≫ a ▷ M) :
    X ◁ a ▷ B ≫ f'.across g = f.across g ≫ (a ▷ B) ▷ Y := by
  simpa only [tensorHom_id] using
    across_natural (g := g) (g' := g) a (𝟙 B) hf (by simp)

end Quiver.Hom
