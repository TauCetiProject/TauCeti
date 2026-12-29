/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# The right action of a left action of a group object

Let a group object `G` of a cartesian monoidal category act on `X` from the left. Then `G` acts on
`X` from the right by `x · g = g⁻¹ • x`. This file defines the morphism `X ⊗ G ⟶ X` of this right
action and proves the unit law and the associativity law. The category need not be braided, and `G`
need not be commutative. For a commutative monoid object in a braided category,
`TauCeti.CategoryTheory.Monoidal.Mod.Sides` has the right action `x · m = m • x`.

## Main declarations

* `CategoryTheory.ModObj.rightSMul`: the morphism `(x, g) ↦ g⁻¹ • x`.
* `CategoryTheory.ModObj.comp_rightSMul`: its value on generalized points.
* `CategoryTheory.ModObj.whiskerLeft_one_comp_rightSMul`: the law `x · 1 = x`.
* `CategoryTheory.ModObj.rightSMul_whiskerRight_comp_rightSMul`: the law
  `(x · g) · h = x · (g * h)`.
* `CategoryTheory.ModObj.lift_snd_inv_fst_comp_rightSMul`: the law `x · g⁻¹ = g • x`.
* `CategoryTheory.ModObj.rightSMul_comp_eq_iff_isModHom`: a morphism is equivariant if and only if
  it commutes with the right actions.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace CategoryTheory.ModObj

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] (G X : C) [GrpObj G] [ModObj G X]

/-- The right action `(x, g) ↦ g⁻¹ • x` of a left action of a group object. -/
def rightSMul : X ⊗ G ⟶ X :=
  (snd X G)⁻¹ • fst X G

theorem rightSMul_def : rightSMul G X = (snd X G)⁻¹ • fst X G := (rfl)

variable {G X} in
/-- On generalized points, the right action sends `(x, g)` to `g⁻¹ • x`. -/
theorem comp_rightSMul {Z : C} (f : Z ⟶ X ⊗ G) :
    f ≫ rightSMul G X = (f ≫ snd X G)⁻¹ • (f ≫ fst X G) := by
  rw [rightSMul_def, comp_smul, GrpObj.comp_inv]

/-- The unit law `x · 1 = x` of the right action. -/
theorem whiskerLeft_one_comp_rightSMul : X ◁ MonObj.one ≫ rightSMul G X = (ρ_ X).hom := by
  have h : snd X (𝟙_ C) ≫ MonObj.one = (1 : X ⊗ 𝟙_ C ⟶ G) := by
    rw [Hom.one_def, toUnit_unique (snd _ _) (toUnit _)]
  simp [comp_rightSMul, h, rightUnitor_hom]

/-- The associativity law `(x · g) · h = x · (g * h)` of the right action. -/
theorem rightSMul_whiskerRight_comp_rightSMul :
    (rightSMul G X ▷ G) ≫ rightSMul G X =
      (α_ X G G).hom ≫ X ◁ MonObj.mul ≫ rightSMul G X := by
  have h : (α_ X G G).hom ≫ snd X (G ⊗ G) ≫ MonObj.mul =
      (fst (X ⊗ G) G ≫ snd X G) * snd (X ⊗ G) G := by
    rw [Hom.mul_def, ← Category.assoc]
    congr 1
    ext <;> simp
  simp [comp_rightSMul, comp_smul, GrpObj.comp_inv, smul_smul, h]

/-- The left action is recovered from the right action: `g • x = x · g⁻¹`. -/
@[simp]
theorem lift_snd_inv_fst_comp_rightSMul :
    lift (snd G X) (fst G X)⁻¹ ≫ rightSMul G X = γ[G, X] := by
  simp [comp_rightSMul, Hom.smul_def]

variable {G X} in
/-- A morphism is equivariant for the left actions if and only if it commutes with the right
actions. -/
theorem rightSMul_comp_eq_iff_isModHom {Y : C} [ModObj G Y] (f : X ⟶ Y) :
    rightSMul G X ≫ f = f ▷ G ≫ rightSMul G Y ↔ IsModHom G f := by
  refine ⟨fun h ↦ ⟨?_⟩, fun _ ↦ ?_⟩
  · rw [selfLeftAction_actionHomRight, ← lift_snd_inv_fst_comp_rightSMul G X,
      ← lift_snd_inv_fst_comp_rightSMul G Y]
    simp only [Category.assoc, h, lift_whiskerRight_assoc, comp_lift_assoc, GrpObj.comp_inv,
      whiskerLeft_snd, whiskerLeft_fst]
  · rw [comp_rightSMul, whiskerRight_snd, whiskerRight_fst, rightSMul_def, IsModHom.map_smul]

end CategoryTheory.ModObj
