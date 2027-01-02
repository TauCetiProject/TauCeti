/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.Basic

/-!
# The twist of three strands

In a balanced category the twist of a product of two objects determines the twist of a product of
three objects. Writing `θ` for the twist, and leading the strand `Y` past `Z` where necessary, the
identity is

`θ_{X ⊗ Y} θ_{X ⊗ Z} θ_{Y ⊗ Z} = θ_X θ_Y θ_Z θ_{X ⊗ Y ⊗ Z}`

in the endomorphisms of `X ⊗ Y ⊗ Z`. Here `θ_{X ⊗ Z}` acts on the first and the third strand: it is
conjugated by the isomorphism `(X ⊗ Y) ⊗ Z ≅ (X ⊗ Z) ⊗ Y` given by the braiding of `Y` and `Z`
(`CategoryTheory.BraidedCategory.rightComm`). In topological terms this is the lantern relation
between Dehn twists of a sphere with four holes.

## Main declarations

* `TauCeti.BalancedCategory.twist_tensor_three`: the three-strand identity, in every balanced
  category.

## References

* B. Bakalov, A. Kirillov Jr., *Lectures on tensor categories and modular functors*, University
  Lecture Series **21**, American Mathematical Society (2001), (3.1.35), where the
  identity is called the lantern identity
* C. Vafa, *Toward classification of conformal theories*, Phys. Lett. B **206** (1988), 421–426
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TauCeti.BalancedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The three-strand identity for a family of endomorphisms, stated without the identity functor. -/
private theorem comp_eq_tensorHom_comp_of_tensor (t : ∀ X : C, X ⟶ X)
    (tn : ∀ {X Y : C} (f : X ⟶ Y), t X ≫ f = f ≫ t Y)
    (tt : ∀ X Y : C, t (X ⊗ Y) = (t X ⊗ₘ t Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom) (X Y Z : C) :
    t (X ⊗ Y) ▷ Z ≫ ((rightComm X Y Z).hom ≫ t (X ⊗ Z) ▷ Y ≫ (rightComm X Y Z).inv) ≫
        ((α_ X Y Z).hom ≫ X ◁ t (Y ⊗ Z) ≫ (α_ X Y Z).inv) =
      ((t X ⊗ₘ t Y) ⊗ₘ t Z) ≫ t ((X ⊗ Y) ⊗ Z) := by
  have hYZ : (β_ Y Z).inv ≫ t (Y ⊗ Z) = (t Z ⊗ₘ t Y) ≫ (β_ Z Y).hom := by
    rw [Iso.inv_comp_eq, tt, braiding_naturality_assoc]
  have hP : (rightComm X Y Z).inv ≫ (α_ X Y Z).hom ≫ X ◁ t (Y ⊗ Z) ≫ (α_ X Y Z).inv =
      ((𝟙 X ⊗ₘ t Z) ⊗ₘ t Y) ≫ (α_ X Z Y).hom ≫ X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv := by
    calc _ = (α_ X Z Y).hom ≫ X ◁ ((β_ Y Z).inv ≫ t (Y ⊗ Z)) ≫ (α_ X Y Z).inv := by
          simp
      _ = _ := by
          rw [hYZ, MonoidalCategory.whiskerLeft_comp, associator_naturality_assoc, id_tensorHom,
            Category.assoc]
  have hQ : t (X ⊗ Z) ▷ Y ≫ ((𝟙 X ⊗ₘ t Z) ⊗ₘ t Y) =
      ((t X ⊗ₘ (t Z ≫ t Z)) ⊗ₘ t Y) ≫ ((β_ X Z).hom ≫ (β_ Z X).hom) ▷ Y := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tn, tt, ← tensorHom_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc]
    simp
  have hR : (rightComm X Y Z).hom ≫ ((t X ⊗ₘ (t Z ≫ t Z)) ⊗ₘ t Y) =
      ((t X ⊗ₘ t Y) ⊗ₘ (t Z ≫ t Z)) ≫ (rightComm X Y Z).hom :=
    (rightComm_hom_naturality _ _ _).symm
  have hS : t (X ⊗ Y) ▷ Z ≫ ((t X ⊗ₘ t Y) ⊗ₘ (t Z ≫ t Z)) =
      ((t X ⊗ₘ t Y) ⊗ₘ t Z) ≫ (t (X ⊗ Y) ⊗ₘ t Z) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tn, Category.id_comp]
  rw [Category.assoc, Category.assoc, hP, reassoc_of% hQ, reassoc_of% hR, reassoc_of% hS,
    tt (X ⊗ Y) Z, braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp

variable [BalancedCategory C]

/-- **The twist of three strands.** The product of the twists of the three pairs of strands of
`(X ⊗ Y) ⊗ Z` is the product of the twists of the single strands and the twist of `(X ⊗ Y) ⊗ Z`. The
twist of the pair `X`, `Z` is conjugated by the braiding of `Y` and `Z`. -/
theorem twist_tensor_three (X Y Z : C) :
    (twist.hom.app (X ⊗ Y) : X ⊗ Y ⟶ X ⊗ Y) ▷ Z ≫
      ((rightComm X Y Z).hom ≫ (twist.hom.app (X ⊗ Z) : X ⊗ Z ⟶ X ⊗ Z) ▷ Y ≫
        (rightComm X Y Z).inv) ≫
      ((α_ X Y Z).hom ≫ X ◁ (twist.hom.app (Y ⊗ Z) : Y ⊗ Z ⟶ Y ⊗ Z) ≫ (α_ X Y Z).inv) =
    (((twist.hom.app X : X ⟶ X) ⊗ₘ (twist.hom.app Y : Y ⟶ Y)) ⊗ₘ (twist.hom.app Z : Z ⟶ Z)) ≫
      twist.hom.app ((X ⊗ Y) ⊗ Z) :=
  -- The components of `twist` are endomorphisms of `(𝟭 C).obj X`, which is `X` by definition.
  comp_eq_tensorHom_comp_of_tensor (fun X ↦ twist.hom.app X) twist_hom_app_comp twist_tensor X Y Z

end TauCeti.BalancedCategory
