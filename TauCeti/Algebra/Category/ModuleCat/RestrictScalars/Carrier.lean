/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The carrier of a module under restriction of scalars

`ModuleCat.restrictScalars_obj_carrier` identifies the underlying type of a
module before and after restriction of scalars.
-/

public section

namespace ModuleCat

universe u w v

/-- Restriction of scalars along a ring homomorphism preserves the underlying type. -/
@[defeq]
theorem restrictScalars_obj_carrier {A : Type u} {B : Type w} [Ring A] [Ring B]
    (f : A →+* B) (N : ModuleCat.{v} B) :
    (↑((restrictScalars f).obj N) : Type v) = ↑N :=
  rfl

end ModuleCat
