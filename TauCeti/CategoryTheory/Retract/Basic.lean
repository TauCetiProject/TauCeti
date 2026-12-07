/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract

/-!
# Retracts

This module extends `Mathlib.CategoryTheory.Retract` with
`CategoryTheory.Retract.r_comp_i_idempotent`, the ambient idempotence equation of a retract.
-/

public section

open CategoryTheory

/-- The projection followed by the inclusion of a `Retract` is idempotent. -/
theorem CategoryTheory.Retract.r_comp_i_idempotent {C : Type*} [Category* C] {X Y : C}
    (e : Retract X Y) : (e.r ≫ e.i) ≫ (e.r ≫ e.i) = e.r ≫ e.i := by
  simp only [Category.assoc, Retract.retract_assoc]
