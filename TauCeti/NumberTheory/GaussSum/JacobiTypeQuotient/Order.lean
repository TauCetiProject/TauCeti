/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Floor
import Mathlib.Data.Int.ModEq

/-!
# The order function of Jacobi-type quotients

Write `⟨x⟩ = x - ⌊x⌋` for the fractional part of a rational number `x`. For a natural number `c`,
this file defines

  `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋` (`TauCeti.jacobiTypeQuotientOrder`),

a function of `x` modulo `ℤ`. By Stickelberger's theorem, `m_c(a / (p - 1))` is the order of the
Jacobi-type quotient `J_c(ω⁻ᵃ, ψ)` at the Teichmüller prime above `p`, normalised by
`ord_P(p) = 1`; that valuation is in
`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Stickelberger`. This file only contains the
arithmetic of `m_c`, which does not depend on ramification theory.

## Main definitions

* `TauCeti.jacobiTypeQuotientOrder c x`: the number `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋`.

## Main results

* `TauCeti.jacobiTypeQuotientOrder_add_intCast`: `m_c(x + n) = m_c(x)` for every integer `n`.
* `TauCeti.jacobiTypeQuotientOrder_zero`, `TauCeti.jacobiTypeQuotientOrder_neg`: `m_c(0) = 0`
  and `m_c(-x) = -m_c(x)`.
* `TauCeti.jacobiTypeQuotientOrder_natCast_div_natCast`: for natural numbers `a` and `n`,
  `m_c(a / n) = ⌊c r / n⌋ - ⌊c r' / n⌋`, where `r = a mod n` and `r' = (n - r) mod n` is the
  residue of `-a`.
-/

public section

namespace TauCeti

/-- The number `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋`, where `⟨x⟩ = x - ⌊x⌋` is the fractional part. It
depends only on `x` modulo `ℤ`, and for `x = a / (p - 1)` it is the order of `J_c(ω⁻ᵃ, ψ)` at the
Teichmüller prime, normalised by `ord_P(p) = 1`
(`TauCeti.valuation_jacobiTypeQuotient_inv_pow_eq_zpow`). -/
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

/-- **`m_c` at a quotient of natural numbers.** For natural numbers `a` and `n`, the fractional
parts of `a / n` and `-a / n` are `r / n` and `r' / n`, where `r = a mod n` and
`r' = (n - r) mod n` is the residue of `-a`, so `m_c(a / n) = ⌊c r / n⌋ - ⌊c r' / n⌋`. -/
theorem jacobiTypeQuotientOrder_natCast_div_natCast (c a n : ℕ) :
    jacobiTypeQuotientOrder c ((a : ℚ) / n) =
      ((c * (a % n) / n : ℕ) : ℤ) - ((c * ((n - a % n) % n) / n : ℕ) : ℤ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hfloor (b : ℕ) : ⌊(c : ℚ) * ((b : ℚ) / n)⌋ = ((c * b / n : ℕ) : ℤ) := by
    rw [← mul_div_assoc, ← Nat.cast_mul, Rat.floor_natCast_div_natCast, Int.natCast_div]
  -- the residue of `-a` modulo `n`
  have hmod : (-(a : ℤ)) % n = (((n - a % n) % n : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Nat.cast_sub (Nat.mod_lt a hn).le, Int.natCast_mod, Int.sub_emod,
      Int.emod_self, zero_sub, Int.emod_emod_of_dvd _ dvd_rfl]
    exact (Int.mod_modEq _ _).neg.symm
  have hneg : Int.fract (-((a : ℚ) / n)) = (((n - a % n) % n : ℕ) : ℚ) / n := by
    rw [← neg_div, ← Int.cast_natCast (R := ℚ) a, ← Int.cast_neg,
      Int.fract_div_intCast_eq_div_intCast_mod, hmod, Int.cast_natCast]
  rw [jacobiTypeQuotientOrder_def, Int.fract_div_natCast_eq_div_natCast_mod, hneg, hfloor, hfloor]

end TauCeti
