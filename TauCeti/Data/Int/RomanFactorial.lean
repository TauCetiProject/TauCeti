/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# The Roman factorial

The Roman factorial extends the factorial to all integers by assigning `(-1)^n / n!`
to `-n - 1`. Its values are nonzero rationals, so they can be used in any
characteristic-zero coefficient field.

The normalization follows D. Loeffler and S. L. Zerbes, *Iwasawa theory and p-adic
L-functions over ℤₚ²-extensions*, Appendix B, before Proposition B.1.
-/

public section

namespace Int

/-- The Roman factorial `Γ*(1 + j)`, extending the factorial by signed reciprocals. -/
def romanFactorial : ℤ → ℚ
  | .ofNat n => n.factorial
  | .negSucc n => (-1) ^ n / (n.factorial : ℚ)

@[simp]
theorem romanFactorial_natCast (n : ℕ) : romanFactorial n = n.factorial := by
  simp [romanFactorial]

@[simp]
theorem romanFactorial_neg_natCast_sub_one (n : ℕ) :
    romanFactorial (-(n : ℤ) - 1) = (-1) ^ n / (n.factorial : ℚ) := by
  rw [← neg_add', ← Int.negSucc_eq, romanFactorial]

@[simp]
theorem romanFactorial_zero : romanFactorial 0 = 1 := by
  simpa using romanFactorial_natCast 0

/-- The leading Gamma factor never vanishes, including at the poles of Gamma. -/
@[simp]
theorem romanFactorial_ne_zero (j : ℤ) : romanFactorial j ≠ 0 := by
  cases j <;> simp [romanFactorial, Nat.factorial_ne_zero]

example : romanFactorial (-2) = -1 := by
  simpa using romanFactorial_neg_natCast_sub_one 1

example : romanFactorial (-3) = 1 / 2 := by
  simpa [Nat.factorial] using romanFactorial_neg_natCast_sub_one 2

example {E : Type*} [DivisionRing E] [CharZero E] (j : ℤ) :
    (romanFactorial j : E) ≠ 0 :=
  Rat.cast_ne_zero.mpr (romanFactorial_ne_zero j)

end Int
