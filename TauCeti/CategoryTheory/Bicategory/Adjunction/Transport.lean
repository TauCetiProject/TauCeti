/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Transport of specified adjunctions along isomorphisms

Replacing either adjoint by an isomorphic 1-cell transports the unit and counit, preserving
both triangle identities. Successive changes compose, identity changes do nothing, and changes
of the two adjoints commute. In particular, changing an adjoint and changing it back recovers
the full specified data. These operations transport adjunctions between paths and their
singleton representatives.
-/

public section

open CategoryTheory Bicategory

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}
  {f f' : a ⟶ b} {g g' : b ⟶ a}

/-- Transport an adjunction by an isomorphism of its left adjoint. -/
def ofIsoLeft (adj : f ⊣ g) (ef : f ≅ f') : f' ⊣ g where
  unit := adj.unit ≫ ef.hom ▷ g
  counit := g ◁ ef.inv ≫ adj.counit
  left_triangle := by
    calc
      _ = (𝟙 a) ◁ ef.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ ef.hom ▷ (𝟙 b) := by
        dsimp only [leftZigzag]
        calc
          _ = adj.unit ▷ f' ⊗≫
              (ef.hom ▷ g ▷ f' ≫ (f' ≫ g) ◁ ef.inv) ⊗≫ f' ◁ adj.counit := by bicategory
          _ = adj.unit ▷ f' ⊗≫
              ((f ≫ g) ◁ ef.inv ≫ ef.hom ▷ g ▷ f) ⊗≫ f' ◁ adj.counit := by
            rw [← whisker_exchange]
          _ = (adj.unit ▷ f' ≫ (f ≫ g) ◁ ef.inv) ⊗≫
              (ef.hom ▷ (g ≫ f) ≫ f' ◁ adj.counit) := by bicategory
          _ = ((𝟙 a) ◁ ef.inv ≫ adj.unit ▷ f) ⊗≫
              (f ◁ adj.counit ≫ ef.hom ▷ (𝟙 b)) := by
            rw [← whisker_exchange, whisker_exchange ef.hom adj.counit]
          _ = _ := by bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory; simp
  right_triangle := by
    dsimp only [rightZigzag]
    bicategory
    simpa [rightZigzag, bicategoricalComp] using adj.right_triangle

/-- Transport an adjunction by an isomorphism of its right adjoint. -/
def ofIsoRight (adj : f ⊣ g) (eg : g ≅ g') : f ⊣ g' where
  unit := adj.unit ≫ f ◁ eg.hom
  counit := eg.inv ▷ f ≫ adj.counit
  left_triangle := by
    dsimp only [leftZigzag]
    bicategory
    simpa [leftZigzag, bicategoricalComp] using adj.left_triangle
  right_triangle := by
    calc
      _ = eg.inv ▷ (𝟙 a) ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ (𝟙 b) ◁ eg.hom := by
        dsimp only [rightZigzag]
        calc
          _ = g' ◁ adj.unit ⊗≫
              (g' ◁ (f ◁ eg.hom) ≫ eg.inv ▷ (f ≫ g')) ⊗≫ adj.counit ▷ g' := by bicategory
          _ = g' ◁ adj.unit ⊗≫
              (eg.inv ▷ (f ≫ g) ≫ g ◁ f ◁ eg.hom) ⊗≫ adj.counit ▷ g' := by
            rw [← whisker_exchange]
          _ = (g' ◁ adj.unit ≫ eg.inv ▷ (f ≫ g)) ⊗≫
              ((g ≫ f) ◁ eg.hom ≫ adj.counit ▷ g') := by bicategory
          _ = (eg.inv ▷ (𝟙 a) ≫ g ◁ adj.unit) ⊗≫
              (adj.counit ▷ g ≫ (𝟙 b) ◁ eg.hom) := by
            rw [← whisker_exchange, ← whisker_exchange]
          _ = _ := by bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory; simp

@[simp]
theorem ofIsoLeft_unit (adj : f ⊣ g) (ef : f ≅ f') :
    (adj.ofIsoLeft ef).unit = adj.unit ≫ ef.hom ▷ g := (rfl)

@[simp]
theorem ofIsoLeft_counit (adj : f ⊣ g) (ef : f ≅ f') :
    (adj.ofIsoLeft ef).counit = g ◁ ef.inv ≫ adj.counit := (rfl)

@[simp]
theorem ofIsoRight_unit (adj : f ⊣ g) (eg : g ≅ g') :
    (adj.ofIsoRight eg).unit = adj.unit ≫ f ◁ eg.hom := (rfl)

@[simp]
theorem ofIsoRight_counit (adj : f ⊣ g) (eg : g ≅ g') :
    (adj.ofIsoRight eg).counit = eg.inv ▷ f ≫ adj.counit := (rfl)

@[simp]
theorem ofIsoLeft_refl (adj : f ⊣ g) : adj.ofIsoLeft (Iso.refl f) = adj := by
  ext <;> simp

@[simp]
theorem ofIsoRight_refl (adj : f ⊣ g) : adj.ofIsoRight (Iso.refl g) = adj := by
  ext <;> simp

/-- Successive changes of the left adjoint compose. -/
@[simp]
theorem ofIsoLeft_trans {f'' : a ⟶ b} (adj : f ⊣ g) (ef : f ≅ f') (ef' : f' ≅ f'') :
    (adj.ofIsoLeft ef).ofIsoLeft ef' = adj.ofIsoLeft (ef ≪≫ ef') := by
  ext <;> simp [Category.assoc]

/-- Successive changes of the right adjoint compose. -/
@[simp]
theorem ofIsoRight_trans {g'' : b ⟶ a} (adj : f ⊣ g) (eg : g ≅ g') (eg' : g' ≅ g'') :
    (adj.ofIsoRight eg).ofIsoRight eg' = adj.ofIsoRight (eg ≪≫ eg') := by
  ext <;> simp [Category.assoc]

/-- Changing the two adjoints in either order gives the same specified adjunction. -/
theorem ofIsoRight_ofIsoLeft (adj : f ⊣ g) (ef : f ≅ f') (eg : g ≅ g') :
    (adj.ofIsoLeft ef).ofIsoRight eg = (adj.ofIsoRight eg).ofIsoLeft ef := by
  ext
  · simp only [ofIsoRight_unit, ofIsoLeft_unit, Category.assoc]
    rw [whisker_exchange]
  · simp only [ofIsoRight_counit, ofIsoLeft_counit, ← Category.assoc]
    rw [whisker_exchange]

end CategoryTheory.Bicategory.Adjunction
