/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Norm inequalities in normed lattices

A solid norm is monotone on the nonnegative cone.
-/

public section

/-- A solid norm is monotone on the nonnegative cone. -/
theorem norm_le_norm_of_nonneg_of_le {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ :=
  norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)])
