/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Limits of shifted additive coyoneda functors

`CategoryTheory.preservesLimits_shift_preadditiveCoyoneda_obj` gives preservation of limits
by each shift of the additive functor represented by an object of a category with shifts.
-/

public section

namespace CategoryTheory

open Limits

/-- Each integer shift of additive coyoneda preserves small limits, including countable
products. -/
theorem preservesLimits_shift_preadditiveCoyoneda_obj {D : Type*} [Category* D] [Preadditive D]
    [HasShift D ℤ] (X : Dᵒᵖ) (q : ℤ) :
    PreservesLimits ((preadditiveCoyoneda.obj X).shift q) := by
  exact preservesLimits_of_natIso ((preadditiveCoyoneda.obj X).isoShift q)

end CategoryTheory
