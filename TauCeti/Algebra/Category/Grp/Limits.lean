/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits

import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Limits of groups and additive groups

Mathlib's `GrpCat.sectionsGroup` makes the sections of a functor `F : J ⥤ GrpCat` a group, with
the pointwise operations. This file records these operations and their additive analogues. It also
identifies the elements of a limiting fan in abelian groups with their families of projections.

## Main results

* `GrpCat.sections_mul_val`: the value of a product of sections is the product of the values.
* `GrpCat.sections_inv_val`: the value of the inverse of a section is the inverse of its value.
-/

@[expose] public section

open CategoryTheory

universe v u w

variable {J : Type v} [Category.{w} J] {F : J ⥤ GrpCat.{u}}

namespace GrpCat

/-- The identity section takes the value `1` at each object. -/
@[to_additive (attr := simp) /-- The zero section takes the value `0` at each object. -/]
lemma sections_one_val (j : J) : (1 : (F ⋙ forget GrpCat).sections).val j = 1 :=
  (rfl)

/-- The value of a product of sections is the product of their values. -/
@[to_additive (attr := simp) /-- The value of a sum of sections is the sum of their values. -/]
lemma sections_mul_val (s t : (F ⋙ forget GrpCat).sections) (j : J) :
    (s * t).val j = s.val j * t.val j :=
  (rfl)

/-- The value of the inverse of a section is the inverse of its value. -/
@[to_additive (attr := simp)
/-- The value of the negation of a section is the negation of its value. -/]
lemma sections_inv_val (s : (F ⋙ forget GrpCat).sections) (j : J) : s⁻¹.val j = (s.val j)⁻¹ :=
  (rfl)

/-- The value of a quotient of sections is the quotient of their values. -/
@[to_additive (attr := simp)
/-- The value of a difference of sections is the difference of their values. -/]
lemma sections_div_val (s t : (F ⋙ forget GrpCat).sections) (j : J) :
    (s / t).val j = s.val j / t.val j :=
  (rfl)

end GrpCat

namespace AddCommGrpCat

open CategoryTheory.Limits

/-- A limiting fan of abelian groups identifies elements of its vertex with families of
elements in its factors. -/
theorem bijective_fan_projections {ι : Type w} {X : ι → AddCommGrpCat.{u}}
    {c : Fan X} (hc : IsLimit c) : Function.Bijective (fun x : c.pt ↦ fun i ↦ c.proj i x) := by
  constructor
  · intro x y hxy
    exact Concrete.isLimit_ext _ hc x y (fun i ↦ congrFun hxy i.as)
  · intro y
    let h := (Fan.isLimitMapConeEquiv (forget AddCommGrpCat.{u}) X c)
      (isLimitOfPreserves (forget AddCommGrpCat.{u}) hc)
    let q : Fan (fun i ↦ (forget AddCommGrpCat.{u}).obj (X i)) :=
      Fan.mk PUnit.{u + 1} fun i ↦ ↾fun _ ↦ y i
    exact ⟨h.lift q PUnit.unit, funext fun i ↦
      congrArg (fun f ↦ f PUnit.unit) (h.fac q (Discrete.mk i))⟩

end AddCommGrpCat
