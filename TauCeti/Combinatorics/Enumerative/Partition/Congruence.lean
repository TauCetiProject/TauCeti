/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import TauCeti.RingTheory.PowerSeries.Cartier
import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun

/-!
# Partition congruences from the Cartier operator

Over `ZMod p` for a prime `p`, write `Π = ∑ₙ p(n) Xⁿ` for the partition series
(`Nat.Partition.partCountGenFun 1`) and `E` for the Euler product `∏_{n ≥ 1} (1 - Xⁿ)`. Since
`Π E = 1` (`Nat.Partition.partCountGenFun_mul_formalQPochhammerTail` with
`TauCeti.formalQPochhammerTail_one`), `Π = Π^p E^{p-1}`, and `Π^p` is a series in `X^p`, so
the Cartier operator extracting the coefficients at `p n + r` sends `Π` to `Π` times the
extraction from `E^{p-1}` (`PowerSeries.cartier_pow_card_mul`).
Hence `p` divides every `p(p n + r)` as soon as the coefficients of `E^{p-1}` at `p n + r` vanish
modulo `p`. Ramanujan's congruences modulo `5` and `7` are instances.

## Main results

* `TauCeti.dvd_card_partition_mul_add_of_cartier_eq_zero`: the criterion above.
-/

public section

open PowerSeries

namespace TauCeti

/-- If the coefficients of `E^{p-1}` at the exponents `p n + r` vanish over `ZMod p`, where `E` is
the Euler product, then `p` divides every `p(p n + r)`. -/
theorem dvd_card_partition_mul_add_of_cartier_eq_zero {p r : ℕ} [Fact p.Prime] (hr : r < p)
    (hE : cartier (ZMod p) p r (pentagonalSeries (ZMod p) ^ (p - 1)) = 0) (n : ℕ) :
    p ∣ Fintype.card (p * n + r).Partition := by
  set P := Nat.Partition.partCountGenFun (1 : ZMod p)
  have hinv : P * pentagonalSeries (ZMod p) = 1 := by
    rw [← formalQPochhammerTail_one]
    exact Nat.Partition.partCountGenFun_mul_formalQPochhammerTail 1
  -- `Π = Π^{k+1} E^k` for every `k`, in particular for `k = p - 1`.
  have hP : P ^ (p - 1 + 1) * pentagonalSeries (ZMod p) ^ (p - 1) = P := by
    rw [pow_succ', mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
  rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_le] at hP
  have hc := cartier_pow_card_mul (K := ZMod p) r (by rwa [ZMod.card]) P
    (pentagonalSeries (ZMod p) ^ (p - 1))
  rw [ZMod.card, hP, hE, mul_zero] at hc
  simpa [P, ZMod.natCast_eq_zero_iff] using congrArg (coeff n) hc

end TauCeti
