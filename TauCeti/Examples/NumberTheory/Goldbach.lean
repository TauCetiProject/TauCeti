/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Goldbach
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum

/-!
# Checks for the Goldbach ranges

* `EvenGoldbachUpTo 30` by a finite search, and with it `OddGoldbachUpTo 33` (for instance
  `30 = 7 + 23` and `33 = 3 + 7 + 23`).
* The lower limits `4` and `7` are needed: `2` is not a sum of two primes and `5` is not a sum of
  three.
* Bertrand's postulate puts a prime in `(x/2, x]` for every natural `x ≥ 2`, so the interval
  transfer with `Δ = 2` and `x₀ = 2` turns `EvenGoldbachUpTo 30` and the vacuous
  `OddGoldbachUpTo 6` into `OddGoldbachUpTo 56`.
* Ramaré and Saouter's short interval, taken as a hypothesis, with the even verification up to
  `4 · 10¹⁸`, gives the ternary range up to `(4 · 10¹⁸ - 4) · 28314000 + 4`.
-/

public section

namespace TauCeti.Examples.NumberTheory.Goldbach

open TauCeti

/-- A finite search verifies the even Goldbach range up to `30`. -/
theorem evenGoldbachUpTo_thirty : EvenGoldbachUpTo 30 := by
  rw [evenGoldbachUpTo_iff_forall_le_floor, Nat.floor_ofNat]
  decide

example : OddGoldbachUpTo 33 :=
  evenGoldbachUpTo_thirty.oddGoldbachUpTo_add_three.mono (by norm_num)

/-- `2` is not a sum of two primes, so the even range cannot start below `4`. -/
example : ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 = p + q := by
  rintro ⟨p, q, hp, hq, h⟩
  have := hp.two_le
  have := hq.two_le
  omega

/-- `5` is not a sum of three primes, so the odd range cannot start below `7`. -/
example : ¬∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 5 = p + q + r := by
  rintro ⟨p, q, r, hp, hq, hr, h⟩
  have := hp.two_le
  have := hq.two_le
  have := hr.two_le
  omega

/-- Bertrand's postulate as a short-interval statement: for every natural `x ≥ 2` the interval
`(x/2, x]` contains a prime. -/
theorem exists_prime_half_lt_le (x : ℕ) (hx : (2 : ℝ) ≤ x) :
    ∃ p : ℕ, p.Prime ∧ (x : ℝ) * (1 - 1 / 2) < p ∧ p ≤ x := by
  have hx : 2 ≤ x := by exact_mod_cast hx
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (x / 2) (by omega)
  refine ⟨p, hp, ?_, by omega⟩
  have : (x : ℝ) < 2 * p := by exact_mod_cast (show x < 2 * p by omega)
  linarith

example : OddGoldbachUpTo 56 := by
  have := oddGoldbachUpTo_of_primeGaps exists_prime_half_lt_le evenGoldbachUpTo_thirty
    (oddGoldbachUpTo_of_lt_seven (by norm_num))
  norm_num at this
  exact this

/-- Ramaré and Saouter's short interval (a prime in `(x (1 - 1/28314000), x]` for every
`x > 10726905041`) and the even verification up to `4 · 10¹⁸` of Oliveira e Silva, Herzog and
Pardi, both taken as hypotheses, give the ternary range up to
`113255999999999999886744004 ≈ 1.1326 · 10²⁶`. -/
example
    (hRS : ∀ x : ℕ, (10726905042 : ℝ) ≤ x →
      ∃ p : ℕ, p.Prime ∧ (x : ℝ) * (1 - 1 / 28314000) < p ∧ p ≤ x)
    (hE : EvenGoldbachUpTo (4 * 10 ^ 18)) :
    OddGoldbachUpTo 113255999999999999886744004 := by
  have hO : OddGoldbachUpTo (10726905042 + 4) :=
    hE.oddGoldbachUpTo_add_three.mono (by norm_num)
  have := oddGoldbachUpTo_of_primeGaps hRS hE hO
  norm_num at this
  exact this

end TauCeti.Examples.NumberTheory.Goldbach
