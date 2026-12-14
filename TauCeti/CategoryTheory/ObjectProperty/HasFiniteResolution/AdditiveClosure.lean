/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic

import Mathlib.Order.Directed

/-!
# Finite resolutions in the additive closure of one object

If `P` is closed under binary products, a finite `P`-resolution is already a resolution by
objects in `add T` for some `T` satisfying `P`. The same holds for finite coresolutions.
-/

public section

universe v u

namespace CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength

open Limits Opposite TauCeti

private theorem exists_of_directed {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {ι : Type*} {P : ObjectProperty C} {Q : ι → ObjectProperty C}
    (hQ : Directed (· ≤ ·) Q) (hPQ : ∀ X, P X → ∃ i, Q i X)
    {n : ℕ} {M : C} (h : P.hasFiniteResolutionOfLength n M) :
    ∃ i, (Q i).hasFiniteResolutionOfLength n M := by
  induction h with
  | zero X hX =>
    obtain ⟨i, hi⟩ := hPQ X hX
    exact ⟨i, .zero X hi⟩
  | succ S n hS h₂ _ ih =>
    obtain ⟨i, hi⟩ := hPQ S.X₂ h₂
    obtain ⟨j, hj⟩ := ih
    obtain ⟨k, hik, hjk⟩ := hQ i j
    exact ⟨k, .succ S n hS (hik _ hi) (monotone hjk _ hj)⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {P : ObjectProperty C} [P.IsClosedUnderBinaryProducts] {n : ℕ} {M : C}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private theorem directed_additiveClosure :
    Directed (· ≤ ·) (fun T : Subtype P ↦ additiveClosure T.val) := by
  intro X Y
  let b := BinaryBiproduct.bicone X.val Y.val
  exact ⟨⟨b.pt, P.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit _ _) X.property Y.property⟩,
    b.retract_left.additiveClosure_le, b.retract_right.additiveClosure_le⟩

/-- A finite `P`-resolution of length `n` is already a resolution of length `n` by objects in the
additive closure of one object satisfying `P`. -/
theorem exists_additiveClosure (h : P.hasFiniteResolutionOfLength n M) :
    ∃ T : C, P T ∧ (additiveClosure T).hasFiniteResolutionOfLength n M := by
  obtain ⟨T, hT⟩ := exists_of_directed directed_additiveClosure
    (fun X hX ↦ ⟨⟨X, hX⟩, additiveClosure_self X⟩) h
  exact ⟨T.val, T.property, hT⟩

/-- A finite `P`-coresolution of length `n` is already a coresolution of length `n` by objects in
the additive closure of one object satisfying `P`. -/
theorem exists_additiveClosure_op (h : P.op.hasFiniteResolutionOfLength n (op M)) :
    ∃ T : C, P T ∧ (additiveClosure T).op.hasFiniteResolutionOfLength n (op M) := by
  have hQ : Directed (· ≤ ·) (fun T : Subtype P ↦ (additiveClosure T.val).op) :=
    Directed.mono_comp (· ≤ ·) (g := ObjectProperty.op) (fun ⦃_ _⦄ h ↦ op_monotone h)
      directed_additiveClosure
  obtain ⟨T, hT⟩ := exists_of_directed hQ
    (fun X hX ↦ ⟨⟨X.unop, hX⟩, additiveClosure_self X.unop⟩) h
  exact ⟨T.val, T.property, hT⟩

end CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength
