/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Rat

/-!
# Rational smoothing for Siegel units

The expression `rationalSmoothing c g gc` is the additive formula used for rationalized Siegel
units in Kato's smoothing identity (Kato, 2004, §1.10). The lemmas `rationalSmoothing_add` and
`rationalSmoothing_sub` give its laws for sums and differences of pairs. For equal inputs,
`rationalSmoothing_self` gives the scalar `c² - 1` using the rational module laws.
-/

public section

namespace TauCeti

variable {M : Type*}

/-- The algebraic smoothing expression `c² • g - gc`, where `g` represents the original class
and `gc` the class at the index multiplied by `c`. -/
abbrev rationalSmoothing [Sub M] [SMul ℚ M] (c : ℚ) (g gc : M) : M :=
  c ^ 2 • g - gc

/-- The defining formula for `rationalSmoothing`. -/
@[simp]
theorem rationalSmoothing_def [Sub M] [SMul ℚ M] (c : ℚ) (g gc : M) :
    rationalSmoothing c g gc = c ^ 2 • g - gc := rfl

/-- At fixed `c`, `rationalSmoothing` sends componentwise addition of input pairs to addition. -/
theorem rationalSmoothing_add [AddCommGroup M] [DistribSMul ℚ M] (c : ℚ) (g gc h hc : M) :
    rationalSmoothing c (g + h) (gc + hc) =
      rationalSmoothing c g gc + rationalSmoothing c h hc := by
  simp only [rationalSmoothing, smul_add, add_sub_add_comm]

/-- At fixed `c`, `rationalSmoothing` sends componentwise subtraction of pairs to subtraction. -/
theorem rationalSmoothing_sub [AddCommGroup M] [DistribSMul ℚ M] (c : ℚ) (g gc h hc : M) :
    rationalSmoothing c (g - h) (gc - hc) =
      rationalSmoothing c g gc - rationalSmoothing c h hc := by
  simp only [rationalSmoothing, smul_sub, sub_sub_sub_comm]

/-- For equal inputs, smoothing acts by the scalar `c² - 1`, so at `c = 5` the result
is `24 • g`. -/
@[simp]
theorem rationalSmoothing_self [AddCommGroup M] [Module ℚ M] (c : ℚ) (g : M) :
    rationalSmoothing c g g = (c ^ 2 - 1) • g := by
  simp only [rationalSmoothing, sub_smul, one_smul]

end TauCeti
