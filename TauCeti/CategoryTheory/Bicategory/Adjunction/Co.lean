/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Co
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions in the 2-cell dual

Reversing the 2-cells of a bicategory exchanges left and right adjoints. An adjunction
`f ⊣ g` gives an adjunction `op g ⊣ op f` in `TauCeti.Bicategory.Co B`, whose unit is the
opposite of the original counit and whose counit is the opposite of the original unit.
The constructions `Adjunction.co` and `Adjunction.unco` are mutually inverse on specified
adjunctions, including their units and counits, and are bundled as `Adjunction.coEquiv`.

This duality allows results about right adjoints to be used for left adjoints while retaining
the specified adjunction data, for example when tight duality exchanges companions and
conjoints in a pseudo double category.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), 75–103: duality of 2-categories.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, §5: companion–conjoint adjunctions.
-/

public section

universe w v u

namespace TauCeti.Bicategory.Co

open CategoryTheory CategoryTheory.Bicategory Opposite

variable {B : Type u} [Bicategory.{w, v} B] {a b : Co B} {f : a ⟶ b} {g : b ⟶ a}

/-- Reversing 2-cells turns the left triangle pasting into the right triangle pasting. -/
@[simp]
theorem unop_leftZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    (leftZigzag η ε).unop = rightZigzag ε.unop η.unop := by
  simp [leftZigzag, rightZigzag, bicategoricalComp]

/-- Reversing 2-cells turns the right triangle pasting into the left triangle pasting. -/
@[simp]
theorem unop_rightZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    (rightZigzag η ε).unop = leftZigzag ε.unop η.unop := by
  simp [leftZigzag, rightZigzag, bicategoricalComp]

end TauCeti.Bicategory.Co

namespace CategoryTheory.Bicategory.Adjunction

open Opposite TauCeti.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Reversing 2-cells exchanges the two adjoints and the unit and counit. -/
def co {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    Adjunction (B := Co B) (a := Co.co b) (b := Co.co a) (op g) (op f) where
  unit := adj.counit.op
  counit := adj.unit.op
  left_triangle := by
    apply Co.hom₂_ext
    rw [Co.unop_leftZigzag, Co.unop_comp₂, Co.unop_rightUnitor_inv,
      Co.unop_leftUnitor_hom]
    exact adj.right_triangle
  right_triangle := by
    apply Co.hom₂_ext
    rw [Co.unop_rightZigzag, Co.unop_comp₂, Co.unop_leftUnitor_inv,
      Co.unop_rightUnitor_hom]
    exact adj.left_triangle

@[simp]
theorem co_unit {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.co.unit = adj.counit.op := (rfl)

@[simp]
theorem co_counit {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.co.counit = adj.unit.op := (rfl)

/-- Recover an adjunction from the reversed adjunction in the 2-cell dual. -/
def unco {a b : Co B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    unop g ⊣ unop f where
  unit := adj.counit.unop
  counit := adj.unit.unop
  left_triangle := by
    simpa only [Co.unop_rightZigzag, Co.unop_comp₂, Co.unop_rightUnitor_hom,
      Co.unop_leftUnitor_inv] using
      congrArg Quiver.Hom.unop adj.right_triangle
  right_triangle := by
    simpa only [Co.unop_leftZigzag, Co.unop_comp₂, Co.unop_leftUnitor_hom,
      Co.unop_rightUnitor_inv] using
      congrArg Quiver.Hom.unop adj.left_triangle

@[simp]
theorem unco_unit {a b : Co B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.unco.unit = adj.counit.unop := (rfl)

@[simp]
theorem unco_counit {a b : Co B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.unco.counit = adj.unit.unop := (rfl)

/-- Dualizing and then recovering an adjunction preserves its full specified data. -/
@[simp]
theorem unco_co {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.co.unco = adj := by
  ext <;> rfl

/-- Recovering and then dualizing an adjunction preserves its full specified data. -/
@[simp]
theorem co_unco {a b : Co B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.unco.co = adj := by
  ext <;> rfl

/-- Specified adjunctions correspond bijectively to reversed adjunctions in the 2-cell dual. -/
def coEquiv {a b : B} (f : a ⟶ b) (g : b ⟶ a) :
    (f ⊣ g) ≃ Adjunction (B := Co B) (op g) (op f) where
  toFun := co
  invFun := unco
  left_inv := unco_co
  right_inv := co_unco

@[simp]
theorem coEquiv_apply {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    coEquiv f g adj = adj.co := (rfl)

@[simp]
theorem coEquiv_symm_apply {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Adjunction (B := Co B) (op g) (op f)) :
    (coEquiv f g).symm adj = adj.unco := (rfl)

/-- The identity adjunction is unchanged by 2-cell duality. -/
@[simp]
theorem co_id (a : B) : (Adjunction.id a).co = Adjunction.id (Co.co a) := by
  ext <;> rfl

/-- The identity adjunction in the dual recovers the original identity adjunction. -/
@[simp]
theorem unco_id (a : Co B) : (Adjunction.id a).unco = Adjunction.id a.unco := by
  ext <;> rfl

/-- Recovering an adjunction from the dual reverses composition of specified adjunctions. -/
@[simp]
theorem unco_comp {a b c : Co B} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (adj₁.comp adj₂).unco = adj₂.unco.comp adj₁.unco := by
  apply Adjunction.ext
  · simp only [unco_unit, comp_unit, comp_counit, compUnit_eq, compCounit_eq]
    simp
  · simp only [unco_counit, comp_unit, comp_counit, compUnit_eq, compCounit_eq]
    simp

/-- Duality reverses composition of specified adjunctions, including their units and counits. -/
@[simp]
theorem co_comp {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (adj₁.comp adj₂).co = adj₂.co.comp adj₁.co := by
  simpa only [unco_co, co_unco] using congrArg co (unco_comp adj₂.co adj₁.co).symm

end CategoryTheory.Bicategory.Adjunction
