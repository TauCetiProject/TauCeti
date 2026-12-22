/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.CategoryTheory.Monoidal.Braided.Basic

/-!
# The centralizer of an object in a braided monoidal category

An object `X` of a braided monoidal category *centralizes* `A` if the double braiding
`(β_ X A).hom ≫ (β_ A X).hom` is the identity of `X ⊗ A`. We define the property
`TauCeti.braidedCentralizer A` of objects centralizing `A`. It is closed under tensor products,
contains the tensor unit and is closed under isomorphisms, so it defines a full braided monoidal
subcategory. The relation it expresses is symmetric.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.20
-/

public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The objects whose double braiding with `A` is trivial. -/
def braidedCentralizer (A : C) : ObjectProperty C :=
  fun X ↦ (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A)

/-- An object centralizes `A` if and only if its double braiding with `A` is the identity. -/
theorem braidedCentralizer_iff {A X : C} :
    braidedCentralizer A X ↔ (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A) := Iff.rfl

/-- Centralizing is a symmetric relation. -/
theorem braidedCentralizer_comm {A X : C} : braidedCentralizer A X ↔ braidedCentralizer X A := by
  rw [braidedCentralizer_iff, braidedCentralizer_iff, Iso.hom_comp_eq_id, Iso.comp_hom_eq_id]

instance (A : C) : (braidedCentralizer A).IsMonoidal where
  prop_unit := by simp [braidedCentralizer_iff, braiding_tensorUnit_left, braiding_tensorUnit_right]
  prop_tensor X Y hX hY := by
    rw [braidedCentralizer_iff] at hX hY ⊢
    simp [braiding_tensor_left_hom, braiding_tensor_right_hom, ← comp_whiskerRight_assoc, hX,
      ← whiskerLeft_comp_assoc, hY]

instance (A : C) : (braidedCentralizer A).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    rw [braidedCentralizer_iff] at h ⊢
    rw [← cancel_epi (e.hom ▷ A), braiding_comp_braiding_naturality_left, reassoc_of% h,
      Category.comp_id]

end TauCeti
