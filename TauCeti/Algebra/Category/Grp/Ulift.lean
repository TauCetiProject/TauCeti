/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Universe lifts of groups

Evaluation of lifted homomorphisms and compatibility with forgetting to types.
-/

public section

open CategoryTheory

universe u v

namespace GrpCat

/-- The lifted homomorphism applies the original homomorphism to the underlying element. -/
@[simp↓]
theorem uliftFunctor_map_apply {G H : GrpCat.{u}} (f : G ⟶ H) (x : ULift.{v} G) :
    uliftFunctor.{v, u}.map f x = ULift.up (f x.down) := by
  rfl

/-- A lifted element has a preimage under the lifted homomorphism precisely when the
original element lies in the range. -/
theorem exists_ulift_map_eq_iff {A B : GrpCat.{u}} (φ : A ⟶ B) (b : B) :
    (∃ a : ULift.{v} A, uliftFunctor.map φ a = ULift.up.{v} b) ↔
      b ∈ φ.hom.range :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨a.down, congrArg ULift.down ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨⟨a⟩, congrArg ULift.up ha⟩⟩

/-- Forgetting a universe-lifted group agrees with universe-lifting its underlying type. -/
theorem uliftFunctor_comp_forget_eq_forget_comp_uliftFunctor :
    uliftFunctor.{v, u} ⋙ forget GrpCat.{max u v} =
      forget GrpCat.{u} ⋙ CategoryTheory.uliftFunctor.{v, u} := by
  rfl

end GrpCat
