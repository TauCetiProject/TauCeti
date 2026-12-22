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
An object property is contravariantly finite if every object has a right approximation, and
covariantly finite if every object has a left approximation. Functorial finiteness means both.
When a right approximation factors through another morphism whose source also satisfies `P`, the
latter is a right approximation too. Two minimal approximations of the same object are isomorphic
over or under that object, respectively.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Section 1.
-/

public section

namespace CategoryTheory.ObjectProperty

universe v u

variable {C : Type u} [Category.{v} C] {P : ObjectProperty C}

/-- A right `P`-approximation has source in `P` and factors all maps from objects in `P` to its
target. -/
@[to_dual (reorder := X M) IsLeftApproximation
  /-- A left `P`-approximation has target in `P` and factors all maps from its source to objects in
  `P`. -/]
def IsRightApproximation (P : ObjectProperty C) {X M : C} (f : X ⟶ M) : Prop :=
  P X ∧ ∀ (Y : C), P Y → ∀ g : Y ⟶ M, ∃ h : Y ⟶ X, h ≫ f = g

/-- Every object admits a right approximation by the property. -/
@[to_dual IsCovariantlyFinite
  /-- Every object admits a left approximation by the property. -/]
def IsContravariantlyFinite (P : ObjectProperty C) : Prop :=
  ∀ M : C, ∃ (X : C) (f : X ⟶ M), P.IsRightApproximation f

/-- Every object admits both a right and a left approximation by the property. -/
def IsFunctoriallyFinite (P : ObjectProperty C) : Prop :=
  P.IsContravariantlyFinite ∧ P.IsCovariantlyFinite

/-- Functorial finiteness is the conjunction of contravariant and covariant finiteness. -/
theorem isFunctoriallyFinite_iff :
    P.IsFunctoriallyFinite ↔ P.IsContravariantlyFinite ∧ P.IsCovariantlyFinite :=
  Iff.rfl

/-- Contravariant finiteness is the existence of right approximations for all objects. -/
@[to_dual isCovariantlyFinite_iff
  /-- Covariant finiteness is the existence of left approximations for all objects. -/]
theorem isContravariantlyFinite_iff :
    P.IsContravariantlyFinite ↔ ∀ M : C, ∃ (X : C) (f : X ⟶ M), P.IsRightApproximation f :=
  Iff.rfl

/-- A right approximation has source in `P` and factors all maps from objects in `P`. -/
@[to_dual (reorder := X M) isLeftApproximation_iff
  /-- A left approximation has target in `P` and factors all maps to objects in `P`. -/]
theorem isRightApproximation_iff {X M : C} {f : X ⟶ M} :
    P.IsRightApproximation f ↔ P X ∧ ∀ (Y : C), P Y → ∀ g : Y ⟶ M, ∃ h : Y ⟶ X, h ≫ f = g :=
  Iff.rfl

/-- A morphism with source in `P` is a right approximation if every map from an object in `P`
to its target factors through it. -/
@[to_dual (reorder := X M)
  /-- A morphism with target in `P` is a left approximation if every map from its source to an
  object in `P` factors through it. -/]
theorem IsRightApproximation.mk {X M : C} {f : X ⟶ M} (hX : P X)
    (h : ∀ (Y : C), P Y → ∀ g : Y ⟶ M, ∃ t : Y ⟶ X, t ≫ f = g) : P.IsRightApproximation f :=
  isRightApproximation_iff.mpr ⟨hX, h⟩

/-- The source of a right approximation satisfies `P`. -/
@[to_dual (reorder := X M)
  /-- The target of a left approximation satisfies `P`. -/]
theorem IsRightApproximation.prop {X M : C} {f : X ⟶ M} (hf : P.IsRightApproximation f) : P X :=
  (isRightApproximation_iff.mp hf).1

/-- A map from an object in `P` factors through a right approximation of the same target. -/
@[to_dual (reorder := X M)
  /-- A map to an object in `P` factors through a left approximation of the same source. -/]
theorem IsRightApproximation.factors {X M : C} {f : X ⟶ M} (hf : P.IsRightApproximation f)
    {Y : C} (hY : P Y) (g : Y ⟶ M) : ∃ h : Y ⟶ X, h ≫ f = g :=
  (isRightApproximation_iff.mp hf).2 Y hY g

/-- A right approximation is epic exactly when its target admits an epimorphism from an object
satisfying the property. -/
@[to_dual (reorder := X M)
  /-- A left approximation is monic exactly when its source admits a monomorphism into an object
  satisfying the property. -/]
theorem IsRightApproximation.epi_iff_exists_epi {X M : C} {f : X ⟶ M}
    (hf : P.IsRightApproximation f) :
    Epi f ↔ ∃ (Y : C) (p : Y ⟶ M), P Y ∧ Epi p := by
  refine ⟨fun h ↦ ⟨X, f, hf.prop, h⟩, ?_⟩
  rintro ⟨Y, p, hY, hp⟩
  obtain ⟨g, hg⟩ := hf.factors hY p
  exact epi_of_epi_fac hg

/-- The identity on an object in `P` is a right approximation. -/
@[to_dual isLeftApproximation_id
  /-- The identity on an object in `P` is a left approximation. -/]
theorem isRightApproximation_id {X : C} (hX : P X) : P.IsRightApproximation (𝟙 X) :=
  IsRightApproximation.mk hX fun _ _ g ↦ ⟨g, Category.comp_id g⟩

/-- Passing to the opposite category turns left approximations into right approximations. -/
@[to_dual (attr := simp) (reorder := M X) isLeftApproximation_op_iff
  /-- Passing to the opposite category turns right approximations into left approximations. -/]
theorem isRightApproximation_op_iff {M X : C} (f : M ⟶ X) :
    P.op.IsRightApproximation f.op ↔ P.IsLeftApproximation f := by
  constructor
  · intro hf
    refine IsLeftApproximation.mk (by simpa only [ObjectProperty.op_iff, Opposite.unop_op]
      using hf.prop) fun Y hY g ↦ ?_
    have hYop : P.op (Opposite.op Y) := by rwa [ObjectProperty.op_iff, Opposite.unop_op]
    obtain ⟨h, hh⟩ := hf.factors hYop g.op
    refine ⟨h.unop, ?_⟩
    simpa only [unop_comp, Quiver.Hom.unop_op] using congrArg Quiver.Hom.unop hh
  · intro hf
    refine IsRightApproximation.mk (by simpa only [ObjectProperty.op_iff, Opposite.unop_op]
      using hf.prop) fun Y hY g ↦ ?_
    obtain ⟨h, hh⟩ := hf.factors ((ObjectProperty.op_iff P Y).mp hY) g.unop
    refine ⟨h.op, ?_⟩
    simpa only [op_comp, Quiver.Hom.op_unop] using congrArg Quiver.Hom.op hh

/-- The opposite of a contravariantly finite property is covariantly finite. -/
@[to_dual
  /-- The opposite of a covariantly finite property is contravariantly finite. -/]
theorem IsContravariantlyFinite.op (h : P.IsContravariantlyFinite) : P.op.IsCovariantlyFinite := by
  refine isCovariantlyFinite_iff.2 fun M ↦ ?_
  obtain ⟨X, f, hf⟩ := isContravariantlyFinite_iff.1 h M.unop
  exact ⟨Opposite.op X, f.op, (isLeftApproximation_op_iff f).2 hf⟩

/-- A morphism with source in `P` is a right approximation if a right approximation factors
through it. -/
@[to_dual (reorder := X Y M)
  /-- A morphism with target in `P` is a left approximation if a left approximation factors
  through it. -/]
theorem IsRightApproximation.of_factors {X Y M : C} {f : X ⟶ M} {g : Y ⟶ M}
    (hf : P.IsRightApproximation f) (hY : P Y) {a : X ⟶ Y} (ha : a ≫ g = f) :
    P.IsRightApproximation g := by
  refine IsRightApproximation.mk hY fun _ hZ k ↦ ?_
  obtain ⟨h, hh⟩ := hf.factors hZ k
  exact ⟨h ≫ a, by rw [Category.assoc, ha, hh]⟩

-- Dualizing the category preserves inclusion of object properties and the whole category.
attribute [to_dual_dont_translate] ObjectProperty

/-- For `P ≤ Q`, a right `P`-approximation of the source of a right `Q`-approximation
gives a right `P`-approximation of the original object by composition. -/
@[to_dual (reorder := X M)
  /-- For `P ≤ Q`, a left `P`-approximation of the target of a left `Q`-approximation
  gives a left `P`-approximation of the original object by composition. -/]
theorem IsRightApproximation.comp {Q : ObjectProperty C} {X Y M : C} {f : X ⟶ Y} {g : Y ⟶ M}
    (hf : P.IsRightApproximation f) (hg : Q.IsRightApproximation g)
    (h : P ≤ Q) :
    P.IsRightApproximation (f ≫ g) := by
  refine IsRightApproximation.mk hf.prop fun Z hZ k ↦ ?_
  obtain ⟨a, ha⟩ := hg.factors (h Z hZ) k
  obtain ⟨b, hb⟩ := hf.factors hZ a
  exact ⟨b, by rw [← Category.assoc, hb, ha]⟩

/-- Minimal right approximations of the same object are isomorphic over that object. -/
theorem IsRightApproximation.exists_iso_of_minimal {X Y M : C} {f : X ⟶ M} {g : Y ⟶ M}
    (hf : P.IsRightApproximation f) (hg : P.IsRightApproximation g)
    (hmf : TauCeti.IsRightMinimal f) (hmg : TauCeti.IsRightMinimal g) :
    ∃ e : X ≅ Y, e.hom ≫ g = f := by
  obtain ⟨a, ha⟩ := hg.factors hf.prop f
  obtain ⟨b, hb⟩ := hf.factors hg.prop g
  have := hmf.isIso_of_factors hmg ha hb
  exact ⟨asIso a, ha⟩

/-- Minimal left approximations of the same object are isomorphic under that object. -/
theorem IsLeftApproximation.exists_iso_of_minimal {M X Y : C} {f : M ⟶ X} {g : M ⟶ Y}
    (hf : P.IsLeftApproximation f) (hg : P.IsLeftApproximation g)
    (hmf : TauCeti.IsLeftMinimal f) (hmg : TauCeti.IsLeftMinimal g) :
    ∃ e : X ≅ Y, f ≫ e.hom = g := by
  obtain ⟨a, ha⟩ := hf.factors hg.prop g
  obtain ⟨b, hb⟩ := hg.factors hf.prop f
  have := hmg.isIso_of_factors hmf ha hb
  exact ⟨asIso a, ha⟩

end CategoryTheory.ObjectProperty
