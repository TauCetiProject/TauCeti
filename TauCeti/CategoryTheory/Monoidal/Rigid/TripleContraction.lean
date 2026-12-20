/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct

/-!
# Contraction of three legs with a dual object

Let `X` be an object of a monoidal category with a right dual `Xᘁ`. Insert the coevaluation in front
of `X`, let `f`, the mate of `g`, and `h` act on the three factors of `X ⊗ Xᘁ ⊗ X`, and contract the
last two factors with the evaluation. The result is the composite of `h`, `g` and `f`.

If a group `G` acts on `X`, it acts on `Xᘁ` by the mates of the inverses. So the action of a triple
`(a, b, c)` on `X ⊗ Xᘁ ⊗ X` contracts to the action of `a * b⁻¹ * c` on `X`. In the proof of the
theorem of Fargues and Scholze on excursion operators, this identity replaces three legs by one leg,
and so gives the relation between excursion operators for products and inverses of group elements.

## Main declarations

* `TauCeti.tripleContraction`: the contraction of three endomorphisms.
* `TauCeti.tripleContraction_eq`: the value of the contraction.
* `TauCeti.tripleContraction_monoidHom`: the case of a group action.
* `TauCeti.comp_apply_comp_of_diagonal`: the same identity for three commuting actions on one object
  and two maps that are equivariant for diagonal actions.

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
`G` on `X`. Let `i : X ⟶ Y` be equivariant if the first two factors act diagonally, and `p : Y ⟶ X`
if the last two factors act diagonally. If `i ≫ p` is the identity, then `(a, b, c)` contracts to
`a * b⁻¹ * c`. -/
theorem comp_apply_comp_of_diagonal {X Y : C} {ρ : G →* End X} {σ : G × G × G →* End Y}
    {i : X ⟶ Y} {p : Y ⟶ X} (hi : ∀ b c, i ≫ (σ (b, b, c)).asHom = (ρ c).asHom ≫ i)
    (hp : ∀ a b, (σ (a, b, b)).asHom ≫ p = p ≫ (ρ a).asHom) (h : i ≫ p = 𝟙 X) (a b c : G) :
    i ≫ (σ (a, b, c)).asHom ≫ p = (ρ (a * b⁻¹ * c)).asHom := by
  have hs : ((a, b, c) : G × G × G) = (a * b⁻¹, 1, 1) * (b, b, c) := by simp
  rw [hs, map_mul, End.mul_asHom, Category.assoc, hp, ← Category.assoc, hi, Category.assoc,
    ← Category.assoc i, h, Category.id_comp, map_mul ρ _ c, End.mul_asHom]

variable [MonoidalCategory C] {X : C} [HasRightDual X]

/-- Insert the coevaluation in front of `X`, apply `f`, the mate of `g`, and `h` to the factors of
`X ⊗ Xᘁ ⊗ X`, and contract the last two factors with the evaluation. -/
def tripleContraction (f g h : X ⟶ X) : X ⟶ X :=
  (λ_ X).inv ≫ η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫ (f ⊗ₘ gᘁ ⊗ₘ h) ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom

theorem tripleContraction_def (f g h : X ⟶ X) :
    tripleContraction f g h = (λ_ X).inv ≫ η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫
      (f ⊗ₘ gᘁ ⊗ₘ h) ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom := (rfl)

/-- **The contraction of three endomorphisms is their composite.** -/
theorem tripleContraction_eq (f g h : X ⟶ X) : tripleContraction f g h = h ≫ g ≫ f := by
  have key : (gᘁ ⊗ₘ h) ≫ ε_ X Xᘁ = (𝟙 Xᘁ ⊗ₘ (h ≫ g)) ≫ ε_ X Xᘁ := by
    rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation, id_tensorHom,
      whiskerLeft_comp_assoc]
  have hf (m : Xᘁ ⊗ X ⟶ Xᘁ ⊗ X) : (f ⊗ₘ m) ≫ X ◁ ε_ X Xᘁ = f ⊗ₘ (m ≫ ε_ X Xᘁ) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have hz := TauCeti.evaluation_coevaluation_tensorHom (Y := Xᘁ) f (h ≫ g)
  rw [hf, ← key, ← hf] at hz
  rw [tripleContraction_def, reassoc_of% hz]
  simp

/-- The contraction of three identities is the identity. -/
@[simp]
theorem tripleContraction_id : tripleContraction (𝟙 X) (𝟙 X) (𝟙 X) = 𝟙 X := by
  simp [tripleContraction_eq]

/-- **The contraction of a group action**: let `G` act on `X` by `ρ` and on the dual by the mates of
the inverses. Then the action of `(a, b, c)` on `X ⊗ Xᘁ ⊗ X` contracts to the action of
`a * b⁻¹ * c`. -/
theorem tripleContraction_monoidHom (ρ : G →* End X) (a b c : G) :
    tripleContraction (ρ a).asHom (ρ b⁻¹).asHom (ρ c).asHom = (ρ (a * b⁻¹ * c)).asHom := by
  rw [tripleContraction_eq, map_mul, map_mul, End.mul_asHom, End.mul_asHom]

end TauCeti
