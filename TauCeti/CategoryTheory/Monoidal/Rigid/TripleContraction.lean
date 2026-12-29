/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Contraction of three legs with a dual object

Let `h : Z ⟶ Y`, `g : Y ⟶ X` and `f : X ⟶ W` be morphisms in a monoidal category, and let `X` and
`Y` have right duals. Insert the coevaluation of `X` in front of `Z`, let `f`, the mate of `g`, and
`h` act on the three factors of `X ⊗ Xᘁ ⊗ Z`, and contract the last two factors with the evaluation
of `Y`. The result is the composite `h ≫ g ≫ f`.

If a group `G` acts on `X`, it acts on `Xᘁ` by the mates of the inverses. So the action of a triple
`(a, b, c)` on `X ⊗ Xᘁ ⊗ X` contracts to the action of `a * b⁻¹ * c` on `X`. In the proof of the
theorem of Fargues and Scholze on excursion operators, this identity replaces three legs by one leg,
and so gives the relation between excursion operators for products and inverses of group elements.

## Main declarations

* `Quiver.Hom.tripleContraction`: the contraction of three morphisms.
* `Quiver.Hom.tripleContraction_eq`: the value of the contraction.
* `MonoidHom.tripleContraction_asHom_eq_asHom_mul_inv_mul`: the case of a group action.

The same identity for an action of `G × G × G` on one object, which needs no monoidal category, is
`TauCeti.comp_asHom_comp_eq_asHom_mul_inv_mul_of_diagonal` in `CategoryTheory/Endomorphism.lean`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.4.1.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] {G : Type*} [Group G]

variable [MonoidalCategory C] {X Y Z W : C} [HasRightDual X] [HasRightDual Y]

/-- Insert the coevaluation of `X` in front of `Z`, apply `f`, the mate of `g`, and `h` to the
factors of `X ⊗ Xᘁ ⊗ Z`, and contract the last two factors with the evaluation of `Y`. -/
def _root_.Quiver.Hom.tripleContraction (f : X ⟶ W) (g : Y ⟶ X) (h : Z ⟶ Y) : Z ⟶ W :=
  (λ_ Z).inv ≫ η_ X Xᘁ ▷ Z ≫ (α_ X Xᘁ Z).hom ≫ (f ⊗ₘ gᘁ ⊗ₘ h) ≫ W ◁ ε_ Y Yᘁ ≫ (ρ_ W).hom

theorem _root_.Quiver.Hom.tripleContraction_def (f : X ⟶ W) (g : Y ⟶ X) (h : Z ⟶ Y) :
    f.tripleContraction g h = (λ_ Z).inv ≫ η_ X Xᘁ ▷ Z ≫ (α_ X Xᘁ Z).hom ≫
      (f ⊗ₘ gᘁ ⊗ₘ h) ≫ W ◁ ε_ Y Yᘁ ≫ (ρ_ W).hom := (rfl)

/-- **The contraction of three morphisms is their composite.** -/
@[simp]
theorem _root_.Quiver.Hom.tripleContraction_eq (f : X ⟶ W) (g : Y ⟶ X) (h : Z ⟶ Y) :
    f.tripleContraction g h = h ≫ g ≫ f := by
  have key : (gᘁ ⊗ₘ h) ≫ ε_ Y Yᘁ = (𝟙 Xᘁ ⊗ₘ (h ≫ g)) ≫ ε_ X Xᘁ := by
    rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation, id_tensorHom,
      whiskerLeft_comp_assoc]
  have hz := f.evaluation_coevaluation_tensorHom (Y := Xᘁ) (h ≫ g)
  rw [tensorHom_comp_whiskerLeft, ← key, ← tensorHom_comp_whiskerLeft] at hz
  rw [Quiver.Hom.tripleContraction_def, reassoc_of% hz]
  simp

/-- **The contraction of a group action**: let `G` act on `X` by `ρ` and on the dual by the mates of
the inverses. Then the action of `(a, b, c)` on `X ⊗ Xᘁ ⊗ X` contracts to the action of
`a * b⁻¹ * c`. -/
theorem _root_.MonoidHom.tripleContraction_asHom_eq_asHom_mul_inv_mul (ρ : G →* End X) (a b c : G) :
    (ρ a).asHom.tripleContraction (ρ b⁻¹).asHom (ρ c).asHom = (ρ (a * b⁻¹ * c)).asHom := by
  rw [Quiver.Hom.tripleContraction_eq, map_mul, map_mul, End.mul_asHom, End.mul_asHom]

end TauCeti
