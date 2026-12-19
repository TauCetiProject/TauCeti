/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Floor
public import TauCeti.Algebra.AddCircle.FloorDiff
import Mathlib.Data.Int.ModEq

/-!
# The order function of Jacobi-type quotients

Write `⟨x⟩ = x - ⌊x⌋` for the fractional part of a rational number `x`. For a natural number `c`,
this file defines

  `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋` (`TauCeti.jacobiTypeQuotientOrder`),

a function of `x` modulo `ℤ`. Its application is proved in
`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Stickelberger`: by Stickelberger's theorem, if
`ψ(x) = ζ ^ x` is an additive character of `𝔽_p` with `ζ - 1` a uniformizer at a prime `P` above
`p`, and `ω` is the Teichmüller character of `P`, then `m_c(a / (p - 1))` is the order of the
Jacobi-type quotient `J_c(ω⁻ᵃ, ψ)` at `P`, normalised by `ord_P(p) = 1`. This file only contains
the arithmetic of `m_c`, which does not depend on ramification theory.

## Main definitions

* `TauCeti.jacobiTypeQuotientOrder c x`: the number `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋`.

## Main results

* `TauCeti.jacobiTypeQuotientOrder_add_intCast`: `m_c(x + n) = m_c(x)` for every integer `n`.
* `TauCeti.jacobiTypeQuotientOrder_zero`, `TauCeti.jacobiTypeQuotientOrder_neg`: `m_c(0) = 0`
  and `m_c(-x) = -m_c(x)`.
* `TauCeti.jacobiTypeQuotientOrder_eq_floorDiff`: `m_c(x)` is `AddCircle.floorDiff c` at the class
  of `x` in `ℚ/ℤ`, the form in which its distribution relation is stated.
* `TauCeti.jacobiTypeQuotientOrder_natCast_div_natCast`: for natural numbers `a` and `n`,
  `m_c(a / n) = ⌊c r / n⌋ - ⌊c r' / n⌋`, where `r = a mod n` and `r' = (n - r) mod n`. For
  `n > 0`, `r'` is the residue of `-a`; for `n = 0` both sides are `0`, by Lean's convention
  `x / 0 = 0`.
-/

public section

namespace TauCeti

/-- The number `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋`, where `⟨x⟩ = x - ⌊x⌋` is the fractional part. It
depends only on `x` modulo `ℤ`. Under the hypotheses of
`TauCeti.valuation_jacobiTypeQuotient_inv_pow_eq_zpow` (`ψ(x) = ζ ^ x` on `𝔽_p` with `ζ - 1` a
uniformizer at a prime `P` above `p`, and `ω` the Teichmüller character of `P`), `m_c(a / (p - 1))`
is the order of `J_c(ω⁻ᵃ, ψ)` at `P`, normalised by `ord_P(p) = 1`. -/
def jacobiTypeQuotientOrder (c : ℕ) (x : ℚ) : ℤ :=
  ⌊(c : ℚ) * Int.fract x⌋ - ⌊(c : ℚ) * Int.fract (-x)⌋

theorem jacobiTypeQuotientOrder_def (c : ℕ) (x : ℚ) :
    jacobiTypeQuotientOrder c x = ⌊(c : ℚ) * Int.fract x⌋ - ⌊(c : ℚ) * Int.fract (-x)⌋ := by
  unfold jacobiTypeQuotientOrder; rfl

/-- `m_c(x)` depends only on `x` modulo `ℤ`. -/
@[simp]
theorem jacobiTypeQuotientOrder_add_intCast (c : ℕ) (x : ℚ) (n : ℤ) :
    jacobiTypeQuotientOrder c (x + n) = jacobiTypeQuotientOrder c x := by
  rw [jacobiTypeQuotientOrder_def, jacobiTypeQuotientOrder_def, Int.fract_add_intCast, neg_add,
    ← Int.cast_neg, Int.fract_add_intCast]

/-- `m_c(0) = 0`. -/
@[simp]
theorem jacobiTypeQuotientOrder_zero (c : ℕ) : jacobiTypeQuotientOrder c 0 = 0 := by
  simp [jacobiTypeQuotientOrder_def]

/-- `m_c(-x) = -m_c(x)`. -/
@[simp]
theorem jacobiTypeQuotientOrder_neg (c : ℕ) (x : ℚ) :
    jacobiTypeQuotientOrder c (-x) = -jacobiTypeQuotientOrder c x := by
  rw [jacobiTypeQuotientOrder_def, jacobiTypeQuotientOrder_def, neg_neg, neg_sub]

/-- **`m_c` at a quotient of natural numbers.** For natural numbers `a` and `n`,
`m_c(a / n) = ⌊c r / n⌋ - ⌊c r' / n⌋`, where `r = a mod n` and `r' = (n - r) mod n`. For `n > 0`,
the fractional parts of `a / n` and `-a / n` are `r / n` and `r' / n`, `r'` being the residue of
`-a`. For `n = 0` both sides are `0`, by Lean's convention `x / 0 = 0`. -/
theorem jacobiTypeQuotientOrder_natCast_div_natCast (c a n : ℕ) :
    jacobiTypeQuotientOrder c ((a : ℚ) / n) =
      ((c * (a % n) / n : ℕ) : ℤ) - ((c * ((n - a % n) % n) / n : ℕ) : ℤ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hfloor (b : ℕ) : ⌊(c : ℚ) * ((b : ℚ) / n)⌋ = ((c * b / n : ℕ) : ℤ) := by
    rw [← mul_div_assoc, ← Nat.cast_mul, Rat.floor_natCast_div_natCast, Int.natCast_div]
  -- the residue of `-a` modulo `n`
  have hmod : (-(a : ℤ)) % n = (((n - a % n) % n : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (Nat.mod_lt a hn).le]
    -- `n - a % n ≡ 0 - a [ZMOD n]`
    have h := Int.modulus_modEq_zero.sub (Int.mod_modEq (a : ℤ) n)
    rw [zero_sub] at h
    exact h.symm
  have hneg : Int.fract (-((a : ℚ) / n)) = (((n - a % n) % n : ℕ) : ℚ) / n := by
    rw [← neg_div, ← Int.cast_natCast (R := ℚ) a, ← Int.cast_neg,
      Int.fract_div_intCast_eq_div_intCast_mod, hmod, Int.cast_natCast]
  rw [jacobiTypeQuotientOrder_def, Int.fract_div_natCast_eq_div_natCast_mod, hneg, hfloor, hfloor]

/-- `m_c(x)` is the function `AddCircle.floorDiff c` of the class of `x` in `ℚ/ℤ`. -/
theorem jacobiTypeQuotientOrder_eq_floorDiff (c : ℕ) (x : ℚ) :
    jacobiTypeQuotientOrder c x = AddCircle.floorDiff c (x : AddCircle (1 : ℚ)) := by
  rw [jacobiTypeQuotientOrder_def, AddCircle.floorDiff_coe, Int.cast_natCast]

end TauCeti
