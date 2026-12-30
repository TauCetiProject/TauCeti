/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Finite support for a family of functors

An object has finite support if only finitely many functors in the family send it to a nonzero
object. This property passes to retracts because every functor preserves retracts.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

variable {ι C : Type*} [Category* C] {D : ι → Type*} [∀ i, Category* (D i)]

/-- The objects `X` such that `(F i).obj X` is nonzero for only finitely many `i`. -/
def finiteSupport (F : ∀ i, C ⥤ D i) : ObjectProperty C :=
  fun X ↦ {i | ¬ IsZero ((F i).obj X)}.Finite

/-- Membership in `finiteSupport F`. -/
lemma finiteSupport_iff (F : ∀ i, C ⥤ D i) (X : C) :
    finiteSupport F X ↔ {i | ¬ IsZero ((F i).obj X)}.Finite := Iff.rfl

/-- If `(F i).obj X` is zero whenever `(F i).obj Y` is, then `X` has finite support if `Y` has. -/
lemma finiteSupport_of_forall_isZero {F : ∀ i, C ⥤ D i} {X Y : C} (hY : finiteSupport F Y)
    (h : ∀ i, IsZero ((F i).obj Y) → IsZero ((F i).obj X)) : finiteSupport F X :=
  hY.subset fun i hi ↦ mt (h i) hi

/-- Objects with finite support are closed under retracts. -/
instance (F : ∀ i, C ⥤ D i) :
    (finiteSupport F).IsStableUnderRetracts where
  of_retract r hY := finiteSupport_of_forall_isZero hY fun i hi ↦
    prop_of_retract IsZero (r.map (F i)) hi

end CategoryTheory.ObjectProperty
