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

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

/-- A solid norm is monotone on the nonnegative cone. -/
theorem norm_le_norm_of_le_of_nonneg {x y : E} (hxy : x ≤ y) (hx : 0 ≤ x) :
    ‖x‖ ≤ ‖y‖ :=
  norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)])

/-- Taking the positive part is norm nonincreasing. -/
theorem norm_posPart_le (x : E) : ‖x⁺‖ ≤ ‖x‖ := by
  rw [← norm_abs_eq_norm x]
  exact norm_le_norm_of_le_of_nonneg (by
    rw [← posPart_add_negPart]
    exact le_add_of_nonneg_right (negPart_nonneg x)) (posPart_nonneg x)

/-- Taking the negative part is norm nonincreasing. -/
theorem norm_negPart_le (x : E) : ‖x⁻‖ ≤ ‖x‖ := by
  rw [← norm_abs_eq_norm x]
  exact norm_le_norm_of_le_of_nonneg (by
    rw [← posPart_add_negPart]
    exact le_add_of_nonneg_left (posPart_nonneg x)) (negPart_nonneg x)

end TauCeti
