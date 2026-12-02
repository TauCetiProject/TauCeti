/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import TauCeti.CategoryTheory.Minimal

/-!
# Approximations by an object property

A right approximation of `M` by `P` is a morphism `X ⟶ M` from an object satisfying `P`
through which every morphism to `M` from such an object factors. Left approximations are dual.
When a right approximation factors through another morphism whose source also satisfies `P`, the
latter is a right approximation too. Two minimal approximations of the same object are isomorphic
over or under that object, respectively.
-/

public section

namespace CategoryTheory.ObjectProperty

universe v u

variable {C : Type u} [Category.{v} C] {P : ObjectProperty C}

/-- A right `P`-approximation has source in `P` and factors all maps from objects in `P` to its
target. -/
@[expose]
def IsRightApproximation (P : ObjectProperty C) {X M : C} (f : X ⟶ M) : Prop :=
  P X ∧ ∀ (Y : C), P Y → ∀ g : Y ⟶ M, ∃ h : Y ⟶ X, h ≫ f = g

/-- A left `P`-approximation has target in `P` and factors all maps from its source to objects in
`P`. -/
@[expose]
def IsLeftApproximation (P : ObjectProperty C) {M X : C} (f : M ⟶ X) : Prop :=
  P X ∧ ∀ (Y : C), P Y → ∀ g : M ⟶ Y, ∃ h : X ⟶ Y, f ≫ h = g

/-- The identity on an object in `P` is a right approximation. -/
theorem isRightApproximation_id {X : C} (hX : P X) : P.IsRightApproximation (𝟙 X) :=
  ⟨hX, fun _ _ g ↦ ⟨g, Category.comp_id g⟩⟩

/-- The identity on an object in `P` is a left approximation. -/
theorem isLeftApproximation_id {X : C} (hX : P X) : P.IsLeftApproximation (𝟙 X) :=
  ⟨hX, fun _ _ g ↦ ⟨g, Category.id_comp g⟩⟩

/-- Passing to the opposite category turns left approximations into right approximations. -/
@[simp]
theorem isRightApproximation_op_iff {M X : C} (f : M ⟶ X) :
    P.op.IsRightApproximation f.op ↔ P.IsLeftApproximation f := by
  constructor
  · rintro ⟨hX, hf⟩
    refine ⟨hX, fun Y hY g ↦ ?_⟩
    obtain ⟨h, hh⟩ := hf (Opposite.op Y) hY g.op
    refine ⟨h.unop, ?_⟩
    simpa only [unop_comp, Quiver.Hom.unop_op] using congrArg Quiver.Hom.unop hh
  · rintro ⟨hX, hf⟩
    refine ⟨hX, fun Y hY g ↦ ?_⟩
    obtain ⟨h, hh⟩ := hf Y.unop hY g.unop
    exact ⟨h.op, by simpa only [op_comp, Quiver.Hom.op_unop] using congrArg Quiver.Hom.op hh⟩

/-- A morphism with source in `P` is a right approximation if a right approximation factors
through it. -/
theorem IsRightApproximation.of_factors {X Y M : C} {f : X ⟶ M} {g : Y ⟶ M}
    (hf : P.IsRightApproximation f) (hY : P Y) {a : X ⟶ Y} (ha : a ≫ g = f) :
    P.IsRightApproximation g := by
  refine ⟨hY, fun Z hZ g ↦ ?_⟩
  obtain ⟨h, hh⟩ := hf.2 Z hZ g
  exact ⟨h ≫ a, by rw [Category.assoc, ha, hh]⟩

/-- A morphism with target in `P` is a left approximation if a left approximation factors
through it. -/
theorem IsLeftApproximation.of_factors {M X Y : C} {f : M ⟶ X} {g : M ⟶ Y}
    (hf : P.IsLeftApproximation f) (hY : P Y) {a : Y ⟶ X} (ha : g ≫ a = f) :
    P.IsLeftApproximation g := by
  refine ⟨hY, fun Z hZ g ↦ ?_⟩
  obtain ⟨h, hh⟩ := hf.2 Z hZ g
  exact ⟨a ≫ h, by rw [← Category.assoc, ha, hh]⟩

/-- Minimal right approximations of the same object are isomorphic over that object. -/
theorem IsRightApproximation.exists_iso_of_minimal {X Y M : C} {f : X ⟶ M} {g : Y ⟶ M}
    (hf : P.IsRightApproximation f) (hg : P.IsRightApproximation g)
    (hmf : IsRightMinimal f) (hmg : IsRightMinimal g) : ∃ e : X ≅ Y, e.hom ≫ g = f := by
  obtain ⟨a, ha⟩ := hg.2 X hf.1 f
  obtain ⟨b, hb⟩ := hf.2 Y hg.1 g
  have := hmf.isIso_of_factors hmg ha hb
  exact ⟨asIso a, ha⟩

/-- Minimal left approximations of the same object are isomorphic under that object. -/
theorem IsLeftApproximation.exists_iso_of_minimal {M X Y : C} {f : M ⟶ X} {g : M ⟶ Y}
    (hf : P.IsLeftApproximation f) (hg : P.IsLeftApproximation g)
    (hmf : IsLeftMinimal f) (hmg : IsLeftMinimal g) : ∃ e : X ≅ Y, f ≫ e.hom = g := by
  obtain ⟨e, he⟩ := ((isRightApproximation_op_iff g).2 hg).exists_iso_of_minimal
    ((isRightApproximation_op_iff f).2 hf) ((isRightMinimal_op_iff g).2 hmg)
    ((isRightMinimal_op_iff f).2 hmf)
  refine ⟨e.unop, ?_⟩
  simpa only [Iso.unop_hom, unop_comp, Quiver.Hom.unop_op] using congrArg Quiver.Hom.unop he

end CategoryTheory.ObjectProperty
