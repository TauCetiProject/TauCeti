/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Effective epimorphisms and products

In a cartesian monoidal category a morphism `p : G ⟶ Q` is a retract of its square `p ⊗ₘ p`,
through the diagonals of `G` and `Q` and the first projections. So `p` is an effective epimorphism
when `p ⊗ₘ p` is one (`TauCeti.effectiveEpi_of_effectiveEpi_tensorHom`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {G Q : C}

/-- The effective epimorphism structure on `p` induced by one on `p ⊗ₘ p`. A morphism `e` out of
`G` which coequalizes the kernel pair of `p` descends along `p ⊗ₘ p` after the first projection;
the descended morphism restricted to the diagonal of `Q` descends `e` along `p`. -/
noncomputable def effectiveEpiStructOfTensorHom (p : G ⟶ Q) [EffectiveEpi (p ⊗ₘ p)] :
    EffectiveEpiStruct p := by
  have hd {W : C} (e : G ⟶ W)
      (w : ∀ {Z : C} (g₁ g₂ : Z ⟶ G), g₁ ≫ p = g₂ ≫ p → g₁ ≫ e = g₂ ≫ e)
      {Z : C} (a b : Z ⟶ G ⊗ G) (hab : a ≫ (p ⊗ₘ p) = b ≫ (p ⊗ₘ p)) :
      a ≫ fst G G ≫ e = b ≫ fst G G ≫ e := by
    simpa using w (a ≫ fst G G) (b ≫ fst G G) (by simpa using congr($hab ≫ fst Q Q))
  have hp : p ≫ lift (𝟙 Q) (𝟙 Q) = lift (𝟙 G) (𝟙 G) ≫ (p ⊗ₘ p) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  exact
    { desc e w := lift (𝟙 Q) (𝟙 Q) ≫ EffectiveEpi.desc (p ⊗ₘ p) (fst G G ≫ e) (hd e w)
      fac e w := by
        rw [← Category.assoc, hp, Category.assoc, EffectiveEpi.fac, lift_fst_assoc,
          Category.id_comp]
      uniq e w m hm := by
        rw [← EffectiveEpi.uniq (p ⊗ₘ p) (fst G G ≫ e) (hd e w) (fst Q Q ≫ m)
          (by rw [tensorHom_fst_assoc, hm]), lift_fst_assoc, Category.id_comp] }

/-- A morphism whose tensor square is an effective epimorphism is an effective epimorphism: it is
a retract of its square through the diagonals. -/
theorem effectiveEpi_of_effectiveEpi_tensorHom (p : G ⟶ Q) [EffectiveEpi (p ⊗ₘ p)] :
    EffectiveEpi p :=
  ⟨⟨effectiveEpiStructOfTensorHom p⟩⟩

end TauCeti
