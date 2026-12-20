/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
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

* `TauCeti.tripleContraction`: the contraction of three morphisms.
* `TauCeti.tripleContraction_eq`: the value of the contraction.
* `TauCeti.tripleContraction_monoidHom`: the case of a group action.
* `TauCeti.comp_asHom_comp_eq_asHom_mul_inv_mul_of_diagonal`: the same identity for an
  action `σ` of `G × G × G` on one object. A map `i` intertwines `ρ c` with `σ (b, b, c)` for each
  `b`, and a map `p` intertwines `σ (a, b, b)` with `ρ a` for each `b`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.4.1.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] {G : Type*} [Group G]

/-- **Contraction of three legs.** Let `σ` be an action of `G × G × G` on `Y` and `ρ` an action of
`G` on `X`. Let `i : X ⟶ Y` satisfy `i ≫ σ (b, b, c) = ρ c ≫ i`, so the diagonal pair `(b, b)` acts
trivially on `i`. Let `p : Y ⟶ X` satisfy `σ (a, b, b) ≫ p = p ≫ ρ a`. If `i ≫ p` is the identity,
then `(a, b, c)` contracts to `a * b⁻¹ * c`. For example, `i` inserts a coevaluation and `p`
contracts with an evaluation. -/
theorem comp_asHom_comp_eq_asHom_mul_inv_mul_of_diagonal {X Y : C} {ρ : G →* End X}
    {σ : G × G × G →* End Y} {i : X ⟶ Y} {p : Y ⟶ X}
    (hi : ∀ b c, i ≫ (σ (b, b, c)).asHom = (ρ c).asHom ≫ i)
    (hp : ∀ a b, (σ (a, b, b)).asHom ≫ p = p ≫ (ρ a).asHom) (h : i ≫ p = 𝟙 X) (a b c : G) :
    i ≫ (σ (a, b, c)).asHom ≫ p = (ρ (a * b⁻¹ * c)).asHom := by
  have hs : ((a, b, c) : G × G × G) = (a * b⁻¹, 1, 1) * (b, b, c) := by simp
  rw [hs, map_mul, End.mul_asHom, Category.assoc, hp, ← Category.assoc, hi, Category.assoc,
    ← Category.assoc i, h, Category.id_comp, map_mul ρ _ c, End.mul_asHom]

variable [MonoidalCategory C] {X Y Z W : C} [HasRightDual X] [HasRightDual Y]

/-- Insert the coevaluation of `X` in front of `Z`, apply `f`, the mate of `g`, and `h` to the
factors of `X ⊗ Xᘁ ⊗ Z`, and contract the last two factors with the evaluation of `Y`. -/
def tripleContraction (f : X ⟶ W) (g : Y ⟶ X) (h : Z ⟶ Y) : Z ⟶ W :=
  (λ_ Z).inv ≫ η_ X Xᘁ ▷ Z ≫ (α_ X Xᘁ Z).hom ≫ (f ⊗ₘ gᘁ ⊗ₘ h) ≫ W ◁ ε_ Y Yᘁ ≫ (ρ_ W).hom

theorem tripleContraction_def (f : X ⟶ W) (g : Y ⟶ X) (h : Z ⟶ Y) :
    tripleContraction f g h = (λ_ Z).inv ≫ η_ X Xᘁ ▷ Z ≫ (α_ X Xᘁ Z).hom ≫
      (f ⊗ₘ gᘁ ⊗ₘ h) ≫ W ◁ ε_ Y Yᘁ ≫ (ρ_ W).hom := (rfl)

/-- **The contraction of three morphisms is their composite.** -/
@[simp]
theorem tripleContraction_eq (f : X ⟶ W) (g : Y ⟶ X) (h : Z ⟶ Y) :
    tripleContraction f g h = h ≫ g ≫ f := by
  have key : (gᘁ ⊗ₘ h) ≫ ε_ Y Yᘁ = (𝟙 Xᘁ ⊗ₘ (h ≫ g)) ≫ ε_ X Xᘁ := by
    rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation, id_tensorHom,
      whiskerLeft_comp_assoc]
  have hf {V : C} (m : Xᘁ ⊗ Z ⟶ V) (e : V ⟶ 𝟙_ C) : (f ⊗ₘ m) ≫ W ◁ e = f ⊗ₘ (m ≫ e) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have hz := TauCeti.evaluation_coevaluation_tensorHom (Y := Xᘁ) f (h ≫ g)
  rw [hf, ← key, ← hf] at hz
  rw [tripleContraction_def, reassoc_of% hz]
  simp

/-- **The contraction of a group action**: let `G` act on `X` by `ρ` and on the dual by the mates of
the inverses. Then the action of `(a, b, c)` on `X ⊗ Xᘁ ⊗ X` contracts to the action of
`a * b⁻¹ * c`. -/
theorem tripleContraction_monoidHom (ρ : G →* End X) (a b c : G) :
    tripleContraction (ρ a).asHom (ρ b⁻¹).asHom (ρ c).asHom = (ρ (a * b⁻¹ * c)).asHom := by
  rw [tripleContraction_eq, map_mul, map_mul, End.mul_asHom, End.mul_asHom]

end TauCeti
