/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.Equivalence
import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Duality

/-!
# Finite resolutions in the additive closure of one object

If `P` is closed under binary products, a finite `P`-resolution is already a resolution by
objects in `add T` for some `T` satisfying `P`. The same holds for finite coresolutions.

A duality between preadditive categories with finite biproducts exchanges resolutions
by `add M` with coresolutions by the additive closure of the dual of `M`, preserving
the length. This comparison applies to any object being resolved.
-/

public section

universe v u

namespace CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength

open Limits Opposite TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {P : ObjectProperty C} [P.IsClosedUnderBinaryProducts] {n : ℕ} {M : C}

/-- A finite `P`-resolution of length `n` is already a resolution of length `n` by objects in the
additive closure of one object satisfying `P`. -/
theorem exists_additiveClosure (h : P.hasFiniteResolutionOfLength n M) :
    ∃ T : C, P T ∧ (additiveClosure T).hasFiniteResolutionOfLength n M := by
  obtain ⟨T, hT⟩ := h.exists_of_directed P.directed_additiveClosure_subtype
    (fun X hX ↦ ⟨⟨X, hX⟩, additiveClosure_self X⟩)
  exact ⟨T.val, T.property, hT⟩

/-- A finite `P`-coresolution of length `n` is already a coresolution of length `n` by objects in
the additive closure of one object satisfying `P`. -/
theorem exists_additiveClosure_op (h : P.op.hasFiniteResolutionOfLength n (op M)) :
    ∃ T : C, P T ∧ (additiveClosure T).op.hasFiniteResolutionOfLength n (op M) := by
  have hQ : Directed (· ≤ ·) (fun T : Subtype P ↦ (additiveClosure T.val).op) :=
    Directed.mono_comp (· ≤ ·) (g := ObjectProperty.op) (fun ⦃_ _⦄ h ↦ op_monotone h)
      P.directed_additiveClosure_subtype
  obtain ⟨T, hT⟩ := h.exists_of_directed hQ
    (fun X hX ↦ ⟨⟨X.unop, hX⟩, additiveClosure_self X.unop⟩)
  exact ⟨T.val, T.property, hT⟩

end CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength

namespace CategoryTheory.Equivalence

open Limits TauCeti

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasFiniteBiproducts C] [HasFiniteBiproducts D]

/-- Under a duality, the dual of `X` admits a length-`n` coresolution by the
additive closure of the dual of `M` exactly when `X` admits a length-`n`
resolution by `add M`. -/
theorem hasFiniteResolutionOfLength_additiveClosure_op_iff (e : Cᵒᵖ ≌ D) {M X : C} (n : ℕ) :
    (additiveClosure (e.functor.obj (Opposite.op M))).op.hasFiniteResolutionOfLength n
      (Opposite.op (e.functor.obj (Opposite.op X))) ↔
    (additiveClosure M).hasFiniteResolutionOfLength n X := by
  let P := (additiveClosure (e.functor.obj (Opposite.op M))).op
  have h : additiveClosure M = P.inverseImage e.rightOp.functor := by
    ext Y
    exact (e.additiveClosure_functor_obj_op_iff (M := M) (X := Y)).symm
  rw [h, ObjectProperty.hasFiniteResolutionOfLength_inverseImage_equivalence]
  rfl

end CategoryTheory.Equivalence
