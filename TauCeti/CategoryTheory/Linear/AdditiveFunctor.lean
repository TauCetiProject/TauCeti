/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Scalars that every additive functor preserves

An additive functor `F` between `R`-linear categories need not be `R`-linear, but it commutes with
multiplication by an integer (`CategoryTheory.Functor.map_intCast_smul`) and by `⅟2`
(`CategoryTheory.Functor.map_invOf_two_smul`).
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- An additive functor commutes with multiplication by an integer. -/
theorem map_intCast_smul (R : Type*) [Ring R] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Additive]
    (n : ℤ) {X Y : C} (f : X ⟶ Y) : F.map ((n : R) • f) = (n : R) • F.map f :=
  _root_.map_intCast_smul (F.mapAddHom (X := X) (Y := Y)) R R n f

/-- An additive functor commutes with multiplication by `⅟2`, because `⅟2 • f + ⅟2 • f = f`. -/
theorem map_invOf_two_smul (R : Type*) [Semiring R] [Invertible (2 : R)] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D]
    (F : C ⥤ D) [F.Additive] {X Y : C} (f : X ⟶ Y) :
    F.map ((⅟2 : R) • f) = (⅟2 : R) • F.map f := by
  have h : F.map ((⅟2 : R) • f) + F.map ((⅟2 : R) • f) = F.map f := by
    rw [← F.map_add, ← add_smul, invOf_two_add_invOf_two, one_smul]
  rw [← h, smul_add, ← add_smul, invOf_two_add_invOf_two, one_smul]

end CategoryTheory.Functor
