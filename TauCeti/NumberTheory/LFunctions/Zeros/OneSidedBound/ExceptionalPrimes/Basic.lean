/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.Order
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt

/-!
# Exceptional primes

Let `D` be admissible data with chain length `m = 2 ^ D.e`, and let `p` be a prime. For `1 < p`
the number `𝔯(p)` is the least `r` with `m ≤ p ^ r`, and `o₀(p)` is the order of `-p` in
`(ℤ/q₀)ˣ`, which is also the order of the base class of the cyclotomic label `u(-p)` at every
level of the tower. The prime `p` is *exceptional* if it is inert in the quadratic base, is not
`±1` modulo `m`, and `o₀(p)` is odd and at most `𝔯(p)`.

For an exceptional prime, the chain length divides the order of `(-p) ^ o₀(p)` modulo `q₁`.
This is the cycle-length divisibility that controls the Frobenius orbits through the primes
above `p` in the marked-prime estimates (`OneSidedBound/Marked`).

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.ceilLogLifts`: `𝔯(p) = ⌈log_p m⌉`.
* `TauCeti.OneSidedBound.Parameters.o₀`: the order of `-p` modulo `q₀`.
* `TauCeti.OneSidedBound.AdmissibleData.IsExceptional`: the exceptional primes.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.ceilLogLifts_le_iff`: for `1 < p`,
  `𝔯(p) ≤ r ↔ m ≤ p ^ r`.
* `TauCeti.OneSidedBound.Parameters.o₀_eq_orderOf_unitsMap_placeOfInt`: `o₀(p)` is the order of
  the base class of the label of `-p` at any level `s` of the tower.
* `TauCeti.OneSidedBound.Parameters.o₀_dvd_orderOf_placeOfInt`: `o₀(p)` divides the order of
  the label `u(-p)` at every level.
* `TauCeti.OneSidedBound.AdmissibleData.IsExceptional.two_pow_dvd_orderOf_neg_pow_o₀`: at an
  exceptional prime, `2 ^ D.e` divides the order of `(-p) ^ o₀(p)` modulo `q₁`.
* `TauCeti.OneSidedBound.AdmissibleData.IsExceptional.two_pow_dvd_orderOf_placeOfInt`: at an
  exceptional prime, `2 ^ D.e` divides the order of `u(-p)` at level `22 * D.e`.

## References

* The definitions follow the formal proof in the folder `grh/src` of
  <https://github.com/lsernau/grh-lean> (Apache 2.0, Copyright 2026 Anthropic, PBC)
  at commit `72fead102f663d5c7a407964a13dc0cf9d977207`: `New.Data.ceilLogLifts`, `New.Data.o₀`
  and `New.Data.IsExceptional` in `New/UpperBound/Size/ShortColumns.lean`. The order-divisibility
  step follows `New.Data.IsExceptional.m_dvd_orderOf` in
  `New/UpperBound/Divisibility/MarkedPrimes.lean`.
-/

public noncomputable section

namespace TauCeti.OneSidedBound

namespace Parameters

variable (P : Parameters)

/-- The number `o₀(p)`: the order of `-p` in `(ℤ/q₀)ˣ`, with the identity for `p` not prime
to `q₀`. -/
def o₀ (p : ℕ) : ℕ := orderOf (Units.unitOrOne ((-p : ℤ) : ZMod P.q₀))

/-- Unfold `o₀(p)`. -/
theorem o₀_def (p : ℕ) : P.o₀ p = orderOf (Units.unitOrOne ((-p : ℤ) : ZMod P.q₀)) := (rfl)

/-- At any level `s`, `o₀(p)` is the order of the reduction modulo `q₀` of the label of `-p`. -/
theorem o₀_eq_orderOf_unitsMap_placeOfInt (s p : ℕ) :
    P.o₀ p = orderOf (ZMod.unitsMap (P.q₀_dvd_q₁ s) (P.placeOfInt s (-(p : ℤ)))) := by
  rw [o₀_def, P.unitsMap_placeOfInt]

/-- The order `o₀(p)` divides the order of the label `u(-p)` at any level `s`: it is the order of
the reduction of that label modulo `q₀`. -/
theorem o₀_dvd_orderOf_placeOfInt (s p : ℕ) :
    P.o₀ p ∣ orderOf (P.placeOfInt s (-(p : ℤ))) := by
  rw [P.o₀_eq_orderOf_unitsMap_placeOfInt s]
  exact orderOf_map_dvd _ _

end Parameters

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The number `𝔯(p)`: for `1 < p`, the least `r` with `2 ^ D.e ≤ p ^ r`. It is `0` for
`p ≤ 1`. -/
def ceilLogLifts (p : ℕ) : ℕ := Nat.clog p (2 ^ D.e)

/-- `𝔯(p)` is the ceiling logarithm of the chain length to base `p`. -/
theorem ceilLogLifts_def (p : ℕ) : D.ceilLogLifts p = Nat.clog p (2 ^ D.e) := (rfl)

/-- For `1 < p`, `𝔯(p) ≤ r` exactly when the chain length is at most `p ^ r`. -/
theorem ceilLogLifts_le_iff {p r : ℕ} (hp : 1 < p) :
    D.ceilLogLifts p ≤ r ↔ 2 ^ D.e ≤ p ^ r :=
  Nat.clog_le_iff_le_pow hp

/-- `p` is *exceptional*: inert in the quadratic base, neither `1` nor `-1` modulo the chain
length `2 ^ D.e`, and `o₀(p)` is odd and at most `𝔯(p)`. -/
structure IsExceptional (p : ℕ) : Prop where
  /-- `p` is inert in the quadratic base. -/
  legendreSym_eq_neg_one : legendreSym P.d p = -1
  /-- `p` is not `1` modulo the chain length. -/
  not_dvd_sub_one : ¬ 2 ^ D.e ∣ p - 1
  /-- `p` is not `-1` modulo the chain length. -/
  not_dvd_add_one : ¬ 2 ^ D.e ∣ p + 1
  /-- The order `o₀(p)` is odd. -/
  odd_o₀ : Odd (P.o₀ p)
  /-- The order `o₀(p)` is at most `𝔯(p)`. -/
  o₀_le_ceilLogLifts : P.o₀ p ≤ D.ceilLogLifts p

/-- An exceptional prime does not split in the quadratic base. -/
theorem IsExceptional.legendreSym_ne_one {D : AdmissibleData P vacuumBound x} {p : ℕ}
    (h : D.IsExceptional p) : legendreSym P.d p ≠ 1 := by
  rw [h.legendreSym_eq_neg_one]
  decide

/-- At an exceptional prime the chain length `2 ^ D.e` divides the order of `(-p) ^ o₀(p)` modulo
`q₁` at level `22 * D.e`: `p` is not `±1` modulo `2 ^ D.e` and `o₀(p)` is odd. -/
theorem IsExceptional.two_pow_dvd_orderOf_neg_pow_o₀ {D : AdmissibleData P vacuumBound x}
    {p : ℕ} (h : D.IsExceptional p) :
    2 ^ D.e ∣ orderOf ((-(p : ZMod (P.q₁ (22 * D.e)))) ^ P.o₀ p) :=
  P.two_pow_dvd_orderOf_neg_natCast_pow_q₁ h.not_dvd_sub_one h.not_dvd_add_one h.odd_o₀

/-- At an exceptional prime `p`, the chain length `2 ^ D.e` divides the order of the label
`u(-p)` at level `22 * D.e`. -/
theorem IsExceptional.two_pow_dvd_orderOf_placeOfInt {D : AdmissibleData P vacuumBound x}
    {p : ℕ} (h : D.IsExceptional p) (hp : p.Prime) :
    2 ^ D.e ∣ orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) := by
  rw [← orderOf_units, P.val_placeOfInt_of_isUnit _ (by
    simpa using (P.isUnit_natCast_of_legendreSym_ne_one hp h.legendreSym_ne_one).neg)]
  push_cast
  exact h.two_pow_dvd_orderOf_neg_pow_o₀.trans (orderOf_pow_dvd _)

end AdmissibleData

end TauCeti.OneSidedBound
