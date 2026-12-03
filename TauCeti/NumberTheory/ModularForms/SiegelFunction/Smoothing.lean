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
units in Kazuya Kato, *p-adic Hodge theory and values of zeta functions of modular forms*,
Astérisque 295 (2004), §§1.4–1.5, pp. 122–123.
The lemmas `rationalSmoothing_zero`, `rationalSmoothing_add`, `rationalSmoothing_sub`,
`rationalSmoothing_neg`, and `rationalSmoothing_smul` give its linearity laws on pairs.
For equal inputs, `rationalSmoothing_self` gives the scalar `c² - 1`.
-/

public section

namespace TauCeti

variable {M : Type*}

/-- The algebraic smoothing expression `c² • g - gc`, where `g` represents the original class
and `gc` the class at the index multiplied by `c`. -/
def rationalSmoothing [Sub M] [SMul ℚ M] (c : ℚ) (g gc : M) : M :=
  c ^ 2 • g - gc

/-- Rewrite `rationalSmoothing` as a scalar multiple minus the second input. -/
theorem rationalSmoothing_eq [Sub M] [SMul ℚ M] (c : ℚ) (g gc : M) :
    rationalSmoothing c g gc = c ^ 2 • g - gc := by
  rfl

/-- Smoothing the pair of zeros gives zero. -/
@[simp]
theorem rationalSmoothing_zero [AddGroup M] [DistribSMul ℚ M] (c : ℚ) :
    rationalSmoothing c (0 : M) 0 = 0 := by
  simp only [rationalSmoothing_eq, smul_zero, sub_self]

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

/-- Smoothing commutes with componentwise negation. -/
theorem rationalSmoothing_neg [AddCommGroup M] [DistribSMul ℚ M] (c : ℚ) (g gc : M) :
    rationalSmoothing c (-g) (-gc) = -rationalSmoothing c g gc := by
  simp only [rationalSmoothing_eq, smul_neg, neg_sub_neg, neg_sub]

/-- Smoothing commutes with scaling both inputs by a rational scalar. -/
theorem rationalSmoothing_smul [AddGroup M] [DistribSMul ℚ M] [SMulCommClass ℚ ℚ M]
    (c r : ℚ) (g gc : M) :
    rationalSmoothing c (r • g) (r • gc) = r • rationalSmoothing c g gc := by
  rw [rationalSmoothing_eq, rationalSmoothing_eq, smul_sub, smul_comm (c ^ 2) r]

/-- For equal inputs, smoothing acts by the scalar `c² - 1`, so at `c = 5` the result
is `24 • g`. -/
@[simp]
theorem rationalSmoothing_self [AddCommGroup M] [Module ℚ M] (c : ℚ) (g : M) :
    rationalSmoothing c g g = (c ^ 2 - 1) • g := by
  simp only [rationalSmoothing, sub_smul, one_smul]

end TauCeti
