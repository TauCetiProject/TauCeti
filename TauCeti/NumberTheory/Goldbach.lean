/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Verified Goldbach ranges and their transfer along short intervals

The binary and ternary Goldbach conjectures are verified numerically up to explicit bounds. This
file names those statements, `TauCeti.EvenGoldbachUpTo H` (every even `n` with `4 ≤ n ≤ H` is a sum
of two primes) and `TauCeti.OddGoldbachUpTo H` (every odd `n` with `7 ≤ n ≤ H` is a sum of three
primes, which may repeat), so that theorems can take a published verification as a hypothesis,
and proves the elementary ways in which such ranges propagate.

The main result is the prime-ladder argument: if every interval `(x (1 - 1/Δ), x]` with `x ≥ x₀`
an integer contains a prime, then the even range up to `H` and the odd range up to `x₀ + 4` give
the odd range up to `(H - 4) Δ + 4`. For odd `n` beyond `x₀ + 4`, subtracting the largest prime
`p ≤ n - 4` leaves an even number between `4` and `H`. Combined with an explicit short-interval
prime theorem and the even verification up to `4 · 10¹⁸`, this is how the ternary range was
pushed far beyond the binary one before Helfgott's proof of the ternary conjecture.

## Main definitions

* `TauCeti.EvenGoldbachUpTo H`: every even `n` with `4 ≤ n ≤ H` is a sum of two primes.
* `TauCeti.OddGoldbachUpTo H`: every odd `n` with `7 ≤ n ≤ H` is a sum of three primes.

## Main results

* `TauCeti.evenGoldbachUpTo_iff`, `TauCeti.oddGoldbachUpTo_iff`: the defining statements, for
  use outside this module.
* `TauCeti.evenGoldbachUpTo_iff_forall_le_floor`, `TauCeti.oddGoldbachUpTo_iff_forall_le_floor`:
  each range is a decidable statement about the natural numbers up to `⌊H⌋₊`, so a fixed range is
  checked by a finite search.
* `TauCeti.evenGoldbachUpTo_antitone`, `TauCeti.oddGoldbachUpTo_antitone`: both are antitone in
  `H`.
* `TauCeti.EvenGoldbachUpTo.oddGoldbachUpTo_add_three`: the even range up to `H` gives the odd
  range up to `H + 3`, by subtracting the prime `3`.
* `TauCeti.oddGoldbachUpTo_of_primeGaps`: the transfer along short intervals containing a prime.

## References

* H. A. Helfgott and D. J. Platt, *Numerical verification of the ternary Goldbach conjecture up
  to 8.875 · 10³⁰*, Exp. Math. 22 (2013), §1, for the prime-ladder argument.
* T. Oliveira e Silva, S. Herzog and S. Pardi, *Empirical verification of the even Goldbach
  conjecture and computation of prime gaps up to 4 · 10¹⁸*, Math. Comp. 83 (2014).
* T. Tao and contributors, *IEANTN: Integrated Explicit Analytic Number Theory Network*, the
  Goldbach blueprint, <https://github.com/teorth/IEANTN>, whose definitions of the two ranges and
  of the interval transfer are followed here.
-/

public section

namespace TauCeti

/-- The even Goldbach conjecture verified up to `H`: every even natural number `n` with
`4 ≤ n ≤ H` is a sum of two primes. -/
def EvenGoldbachUpTo (H : ℝ) : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → (n : ℝ) ≤ H → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

/-- The odd Goldbach conjecture verified up to `H`: every odd natural number `n` with
`7 ≤ n ≤ H` is a sum of three primes, which need not be distinct. -/
def OddGoldbachUpTo (H : ℝ) : Prop :=
  ∀ n : ℕ, Odd n → 7 ≤ n → (n : ℝ) ≤ H → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = p + q + r

variable {H H' : ℝ}

/-- Unfolds `EvenGoldbachUpTo H`: every even `n` with `4 ≤ n ≤ H` is a sum of two primes. -/
theorem evenGoldbachUpTo_iff :
    EvenGoldbachUpTo H ↔
      ∀ n : ℕ, Even n → 4 ≤ n → (n : ℝ) ≤ H → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q :=
  Iff.rfl

/-- Unfolds `OddGoldbachUpTo H`: every odd `n` with `7 ≤ n ≤ H` is a sum of three primes. -/
theorem oddGoldbachUpTo_iff :
    OddGoldbachUpTo H ↔
      ∀ n : ℕ, Odd n → 7 ≤ n → (n : ℝ) ≤ H →
        ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = p + q + r :=
  Iff.rfl

/-- The even Goldbach range up to `H` as a finite search over the natural numbers up to
`⌊H⌋₊`: for each even `n` in `[4, ⌊H⌋₊]` some prime `p ≤ n` has `n - p` prime. The right-hand
side is decidable, so a fixed range can be checked by `decide`. -/
theorem evenGoldbachUpTo_iff_forall_le_floor :
    EvenGoldbachUpTo H ↔
      ∀ n ≤ ⌊H⌋₊, Even n → 4 ≤ n → ∃ p ≤ n, p.Prime ∧ (n - p).Prime := by
  refine forall_congr' fun n ↦ ?_
  constructor
  · rintro h hn hev h4
    obtain ⟨p, q, hp, hq, rfl⟩ := h hev h4 ((Nat.le_floor_iff' (by omega)).1 hn)
    exact ⟨p, by omega, hp, by rwa [Nat.add_sub_cancel_left]⟩
  · rintro h hev h4 hn
    obtain ⟨p, hpn, hp, hq⟩ := h ((Nat.le_floor_iff' (by omega)).2 hn) hev h4
    exact ⟨p, n - p, hp, hq, by omega⟩

/-- The odd Goldbach range up to `H` as a finite search over the natural numbers up to
`⌊H⌋₊`: for each odd `n` in `[7, ⌊H⌋₊]` there are primes `p ≤ n` and `q ≤ n - p` with
`n - p - q` prime. The right-hand side is decidable, so a fixed range can be checked by
`decide`. -/
theorem oddGoldbachUpTo_iff_forall_le_floor :
    OddGoldbachUpTo H ↔
      ∀ n ≤ ⌊H⌋₊, Odd n → 7 ≤ n →
        ∃ p ≤ n, ∃ q ≤ n - p, p.Prime ∧ q.Prime ∧ (n - p - q).Prime := by
  refine forall_congr' fun n ↦ ?_
  constructor
  · rintro h hn hodd h7
    obtain ⟨p, q, r, hp, hq, hr, rfl⟩ := h hodd h7 ((Nat.le_floor_iff' (by omega)).1 hn)
    exact ⟨p, by omega, q, by omega, hp, hq, by rwa [show p + q + r - p - q = r by omega]⟩
  · rintro h hodd h7 hn
    obtain ⟨p, hpn, q, hqn, hp, hq, hr⟩ := h ((Nat.le_floor_iff' (by omega)).2 hn) hodd h7
    exact ⟨p, q, n - p - q, hp, hq, hr, by omega⟩

/-- The even Goldbach range is antitone in its bound: a range verified up to `H'` is verified up
to every `H ≤ H'`. -/
theorem evenGoldbachUpTo_antitone : Antitone EvenGoldbachUpTo :=
  fun _ _ hH h n hev h4 hn ↦ h n hev h4 (hn.trans hH)

/-- The odd Goldbach range is antitone in its bound: a range verified up to `H'` is verified up
to every `H ≤ H'`. -/
theorem oddGoldbachUpTo_antitone : Antitone OddGoldbachUpTo :=
  fun _ _ hH h n hodd h7 hn ↦ h n hodd h7 (hn.trans hH)

/-- An even Goldbach range verified up to `H'` is verified up to every `H ≤ H'`. -/
theorem EvenGoldbachUpTo.mono (h : EvenGoldbachUpTo H') (hH : H ≤ H') : EvenGoldbachUpTo H :=
  evenGoldbachUpTo_antitone hH h

/-- A ternary Goldbach range verified up to `H'` is verified up to every `H ≤ H'`. -/
theorem OddGoldbachUpTo.mono (h : OddGoldbachUpTo H') (hH : H ≤ H') : OddGoldbachUpTo H :=
  oddGoldbachUpTo_antitone hH h

/-- Below `4` the even Goldbach range is vacuous. -/
theorem evenGoldbachUpTo_of_lt_four (hH : H < 4) : EvenGoldbachUpTo H := by
  intro n _ h4 hn
  have : (4 : ℝ) ≤ n := by exact_mod_cast h4
  linarith

/-- Below `7` the odd Goldbach range is vacuous. -/
theorem oddGoldbachUpTo_of_lt_seven (hH : H < 7) : OddGoldbachUpTo H := by
  intro n _ h7 hn
  have : (7 : ℝ) ≤ n := by exact_mod_cast h7
  linarith

/-- The even Goldbach range up to `H` gives the odd range up to `H + 3`: an odd `n ≥ 7` is `3`
plus the even number `n - 3 ≥ 4`. -/
theorem EvenGoldbachUpTo.oddGoldbachUpTo_add_three (h : EvenGoldbachUpTo H) :
    OddGoldbachUpTo (H + 3) := by
  intro n hodd h7 hn
  have hev : Even (n - 3) := Nat.Odd.sub_odd hodd (by decide)
  obtain ⟨p, q, hp, hq, hpq⟩ :=
    h (n - 3) hev (by omega) (by push_cast [show 3 ≤ n by omega]; linarith)
  exact ⟨p, q, 3, hp, hq, Nat.prime_three, by omega⟩

/-- **The interval transfer of Goldbach ranges.** Suppose that for every natural number
`x ≥ x₀` the interval `(x (1 - 1/Δ), x]` contains a prime. Then the even Goldbach range up to `H`
and the odd range up to `x₀ + 4` give the odd range up to `(H - 4) Δ + 4`.

The hypothesis on the gaps is needed at natural numbers only, and no condition on `x₀`, `H` or
`Δ` is imposed: when `Δ ≤ 0` the interval is empty at every natural `x ≥ max x₀ 1`, so the
hypothesis fails. -/
theorem oddGoldbachUpTo_of_primeGaps {Δ x₀ : ℝ}
    (hgap : ∀ x : ℕ, x₀ ≤ x → ∃ p : ℕ, p.Prime ∧ (x : ℝ) * (1 - 1 / Δ) < p ∧ p ≤ x)
    (hE : EvenGoldbachUpTo H) (hO : OddGoldbachUpTo (x₀ + 4)) :
    OddGoldbachUpTo ((H - 4) * Δ + 4) := by
  intro n hodd h7 hn
  rcases le_or_gt (n : ℝ) (x₀ + 4) with hn₀ | hn₀
  · exact hO n hodd h7 hn₀
  -- Above `x₀ + 4`, put `x = n - 4 ≥ 3`, which is at least `x₀`. The largest prime `p ≤ x` lies
  -- in the interval and is odd, and `n - p` is an even number in `[4, H]`.
  have hx : ((n - 4 : ℕ) : ℝ) = n - 4 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  obtain ⟨q, hq, hqx, hqle⟩ := hgap (n - 4) (by rw [hx]; linarith)
  -- The largest prime `p ≤ x` is at least `q` and at least `3`, so it is odd.
  set p := Nat.findGreatest Nat.Prime (n - 4)
  have hp : p.Prime := Nat.findGreatest_spec hqle hq
  have hqp : q ≤ p := Nat.le_findGreatest hqle hq
  have h3p : 3 ≤ p := Nat.le_findGreatest (by omega) Nat.prime_three
  have hpx : p ≤ n - 4 := Nat.findGreatest_le _
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  -- A nonempty interval forces `Δ > 0`.
  replace hqx : (n - 4 : ℝ) - (n - 4) / Δ < q := by
    rw [hx] at hqx
    linarith [show ((n : ℝ) - 4) * (1 - 1 / Δ) = (n - 4) - (n - 4) / Δ by ring]
  have hΔ : 0 < Δ := by
    by_contra hΔ
    have : (n - 4 : ℝ) / Δ ≤ 0 := div_nonpos_iff.2 (.inl ⟨by linarith, not_lt.1 hΔ⟩)
    have : (q : ℝ) ≤ n - 4 := by rw [← hx]; exact_mod_cast hqle
    linarith
  -- Then `n - p < 4 + x / Δ ≤ H`.
  have hpq : (q : ℝ) ≤ p := by exact_mod_cast hqp
  have hmH : ((n - p : ℕ) : ℝ) ≤ H := by
    have : (n - 4 : ℝ) / Δ ≤ H - 4 := (div_le_iff₀ hΔ).2 (by linarith)
    push_cast [show p ≤ n by omega]
    linarith
  obtain ⟨a, b, ha, hb, hab⟩ :=
    hE (n - p) (Nat.Odd.sub_odd hodd hpodd) (by omega) hmH
  exact ⟨p, a, b, hp, ha, hb, by omega⟩

end TauCeti
