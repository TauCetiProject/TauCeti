/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Mathlib.Tactic.Ring

/-!
# Scaling the parameters of a normalised elliptic divisibility sequence

The auxiliary sequence `preNormEDS b c d` of a normalised elliptic divisibility sequence is
homogeneous: if `b`, `c`, `d` are given the weights `6`, `4`, `6`, its `n`-th term has weight
`(n² - 1) / 2` for `n` odd and `(n² - 4) / 2` for `n` even (`preNormEDS_pow_mul`). For the division
polynomials of a Weierstrass curve this is the effect of scaling `bᵢ` by the `i / 2`-th power of a
scalar, as a quadratic twist does.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Exercise 3.7.
-/

public section

variable {R : Type*} [CommRing R] (r b c d : R)

/-- The exponent of `preNormEDS'_pow_mul` at an odd index. -/
private theorem exponent_odd (j : ℕ) :
    (2 * j + 1) ^ 2 / 2 - (if Even (2 * j + 1) then 2 else 0) = 2 * j ^ 2 + 2 * j := by
  rw [ite_eq_right (Nat.not_even_two_mul_add_one j),
    show (2 * j + 1) ^ 2 = 2 * (2 * j ^ 2 + 2 * j) + 1 by ring]
  omega

/-- The exponent of `preNormEDS'_pow_mul` at a positive even index. -/
private theorem exponent_even (j : ℕ) :
    (2 * j + 2) ^ 2 / 2 - (if Even (2 * j + 2) then 2 else 0) = 2 * j ^ 2 + 4 * j := by
  rw [ite_eq_left (by simp [parity_simps]),
    show (2 * j + 2) ^ 2 = 2 * (2 * j ^ 2 + 4 * j + 2) by ring]
  omega

/-- **Homogeneity of `preNormEDS'`**: scaling `b`, `c`, `d` by `r⁶`, `r⁴`, `r⁶` scales the `n`-th
term by `r ^ ((n² - 1) / 2)` for `n` odd and by `r ^ ((n² - 4) / 2)` for `n` even. -/
theorem preNormEDS'_pow_mul (n : ℕ) :
    preNormEDS' (r ^ 6 * b) (r ^ 4 * c) (r ^ 6 * d) n =
      r ^ (n ^ 2 / 2 - if Even n then 2 else 0) * preNormEDS' b c d n := by
  induction n using normEDSRec with
  | zero => simp
  | one => simp
  | two => simp
  | three => simp [show ¬Even 3 by decide]
  | four => simp [show Even 4 by decide]
  | even m h₁ h₂ h₃ h₄ h₅ =>
    rw [preNormEDS'_even, preNormEDS'_even, h₁, h₂, h₃, h₄, h₅]
    obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
    · rw [show 2 * (2 * j + 3) = 2 * (2 * j + 2) + 2 by ring, exponent_even, exponent_odd,
        exponent_even, show 2 * j + 3 = 2 * (j + 1) + 1 by ring, exponent_odd,
        show 2 * j + 4 = 2 * (j + 1) + 2 by ring, exponent_even,
        show 2 * j + 5 = 2 * (j + 2) + 1 by ring, exponent_odd]
      ring
    · rw [show 2 * (2 * j + 1 + 3) = 2 * (2 * j + 3) + 2 by ring, exponent_even,
        show 2 * j + 1 + 1 = 2 * j + 2 by ring, exponent_even,
        show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring, exponent_odd,
        show 2 * j + 1 + 3 = 2 * (j + 1) + 2 by ring, exponent_even,
        show 2 * j + 1 + 4 = 2 * (j + 2) + 1 by ring, exponent_odd,
        show 2 * j + 1 + 5 = 2 * (j + 2) + 2 by ring, exponent_even]
      ring
  | odd m h₁ h₂ h₃ h₄ =>
    rw [preNormEDS'_odd, preNormEDS'_odd, h₁, h₂, h₃, h₄, exponent_odd]
    obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
    · simp only [even_two_mul, ite_true]
      rw [exponent_odd, exponent_even, show 2 * j + 3 = 2 * (j + 1) + 1 by ring, exponent_odd,
        show 2 * j + 4 = 2 * (j + 1) + 2 by ring, exponent_even]
      ring
    · simp only [Nat.not_even_two_mul_add_one, ite_false]
      rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring, exponent_even,
        show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring, exponent_odd,
        show 2 * j + 1 + 3 = 2 * (j + 1) + 2 by ring, exponent_even,
        show 2 * j + 1 + 4 = 2 * (j + 2) + 1 by ring, exponent_odd]
      ring

/-- **Homogeneity of `preNormEDS`**: scaling `b`, `c`, `d` by `r⁶`, `r⁴`, `r⁶` scales the `n`-th
term by `r ^ ((n² - 1) / 2)` for `n` odd and by `r ^ ((n² - 4) / 2)` for `n` even. -/
theorem preNormEDS_pow_mul (n : ℤ) :
    preNormEDS (r ^ 6 * b) (r ^ 4 * c) (r ^ 6 * d) n =
      r ^ (n.natAbs ^ 2 / 2 - if Even n then 2 else 0) * preNormEDS b c d n := by
  simp only [preNormEDS, preNormEDS'_pow_mul, Int.natAbs_even]
  ring
