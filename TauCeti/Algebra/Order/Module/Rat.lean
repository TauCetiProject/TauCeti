/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.Rat

/-!
# Rational scalars on a linearly ordered additive group

On a linearly ordered additive group with a rational module structure,
the map `q ↦ q • x` is automatically strictly increasing for every positive `x`.
Thus `TauCeti.smulPosStrictMono_rat` supplies the order compatibility needed
for extension of scalars from the rationals without an extra monotonicity hypothesis.
-/

public section

/-- In a linearly ordered additive group with a rational module structure,
multiplying a positive element by a rational scalar is strictly increasing in the scalar. -/
theorem TauCeti.smulPosStrictMono_rat (M : Type*) [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] [Module ℚ M] : SMulPosStrictMono ℚ M where
  smul_lt_smul_of_pos_right x hx a b hab := by
    rw [← sub_pos, ← sub_smul, ← nsmul_pos_iff (b - a).den_ne_zero,
      ← smul_assoc, nsmul_eq_mul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact smul_pos (Rat.num_pos.mpr (sub_pos.mpr hab)) hx
