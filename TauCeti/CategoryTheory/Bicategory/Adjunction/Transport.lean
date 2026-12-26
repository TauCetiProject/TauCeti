/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjoint functors up to invertible 2-morphisms

Changing either member of a bicategorical adjunction by an isomorphism transports
the unit, counit and both triangle identities.
-/

public section

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f f' : a ⟶ b} {g g' : b ⟶ a}

namespace Adjunction

/-- Transport an adjunction along an isomorphism of right adjoints. -/
def ofIsoRight (adj : Adjunction f g) (i : g ≅ g') : Adjunction f g' where
  unit := adj.unit ≫ f ◁ i.hom
  counit := i.inv ▷ f ≫ adj.counit
  left_triangle := by
    calc
      _ = adj.unit ▷ f ⊗≫ f ◁ (i.hom ≫ i.inv) ▷ f ⊗≫ f ◁ adj.counit := by bicategory
      _ = leftZigzag adj.unit adj.counit := by rw [i.hom_inv_id]; bicategory
      _ = _ := adj.left_triangle
  right_triangle := by
    calc
      _ = g' ◁ adj.unit ≫ (α_ g' f g).inv ≫
          (g' ≫ f) ◁ i.hom ≫ (i.inv ▷ f ≫ adj.counit) ▷ g' := by bicategory
      _ = g' ◁ adj.unit ≫ i.inv ▷ (f ≫ g) ≫ (α_ g f g).inv ≫
          adj.counit ▷ g ≫ 𝟙 b ◁ i.hom := by rw [whisker_exchange]; bicategory
      _ = i.inv ▷ 𝟙 a ≫ rightZigzag adj.unit adj.counit ≫ 𝟙 b ◁ i.hom := by
        rw [whisker_exchange_assoc, rightZigzag_eq, Category.assoc, Category.assoc]
      _ = _ := by rw [adj.right_triangle]; simp

/-- Transport an adjunction along an isomorphism of left adjoints. -/
def ofIsoLeft (adj : Adjunction f g) (i : f ≅ f') : Adjunction f' g where
  unit := adj.unit ≫ i.hom ▷ g
  counit := g ◁ i.inv ≫ adj.counit
  left_triangle := by
    calc
      _ = adj.unit ▷ f' ≫ (α_ f g f').hom ≫
          i.hom ▷ (g ≫ f') ≫ f' ◁ (g ◁ i.inv ≫ adj.counit) := by bicategory
      _ = adj.unit ▷ f' ≫ (f ≫ g) ◁ i.inv ≫ (α_ f g f).hom ≫
          f ◁ adj.counit ≫ i.hom ▷ 𝟙 b := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 a ◁ i.inv ≫ leftZigzag adj.unit adj.counit ≫ i.hom ▷ 𝟙 b := by
        rw [← whisker_exchange_assoc, leftZigzag_eq, Category.assoc, Category.assoc]
      _ = _ := by rw [adj.left_triangle]; simp
  right_triangle := by
    calc
      _ = g ◁ adj.unit ⊗≫ g ◁ (i.hom ≫ i.inv) ▷ g ⊗≫ adj.counit ▷ g := by bicategory
      _ = rightZigzag adj.unit adj.counit := by rw [i.hom_inv_id]; bicategory
      _ = _ := adj.right_triangle

@[simp]
lemma ofIsoRight_unit (adj : Adjunction f g) (i : g ≅ g') :
    (adj.ofIsoRight i).unit = adj.unit ≫ f ◁ i.hom := by rfl

@[simp]
lemma ofIsoRight_counit (adj : Adjunction f g) (i : g ≅ g') :
    (adj.ofIsoRight i).counit = i.inv ▷ f ≫ adj.counit := by rfl

@[simp]
lemma ofIsoLeft_unit (adj : Adjunction f g) (i : f ≅ f') :
    (adj.ofIsoLeft i).unit = adj.unit ≫ i.hom ▷ g := by rfl

@[simp]
lemma ofIsoLeft_counit (adj : Adjunction f g) (i : f ≅ f') :
    (adj.ofIsoLeft i).counit = g ◁ i.inv ≫ adj.counit := by rfl

end Adjunction

/-- Being a right adjoint is invariant under invertible 2-morphisms. -/
theorem isRightAdjoint_iff_of_iso (i : g ≅ g') : IsRightAdjoint g ↔ IsRightAdjoint g' :=
  ⟨fun _ ↦ IsRightAdjoint.mk ((Adjunction.ofIsRightAdjoint _).ofIsoRight i),
    fun _ ↦ IsRightAdjoint.mk ((Adjunction.ofIsRightAdjoint _).ofIsoRight i.symm)⟩

/-- Being a left adjoint is invariant under invertible 2-morphisms. -/
theorem isLeftAdjoint_iff_of_iso (i : f ≅ f') : IsLeftAdjoint f ↔ IsLeftAdjoint f' :=
  ⟨fun _ ↦ IsLeftAdjoint.mk ((Adjunction.ofIsLeftAdjoint _).ofIsoLeft i),
    fun _ ↦ IsLeftAdjoint.mk ((Adjunction.ofIsLeftAdjoint _).ofIsoLeft i.symm)⟩

end CategoryTheory.Bicategory
