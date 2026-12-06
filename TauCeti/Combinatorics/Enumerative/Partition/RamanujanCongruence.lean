/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Series
public import TauCeti.RingTheory.PowerSeries.Cartier
public import TauCeti.RingTheory.QCalculus.JacobiCube
import Mathlib.Tactic.LinearCombination

/-!
# Ramanujan's partition congruences modulo `5` and `7`

For every `n`, the number of partitions satisfies `p(5n + 4) ≡ 0 (mod 5)` and
`p(7n + 5) ≡ 0 (mod 7)`.

## Main results

* `TauCeti.five_dvd_card_partition`: `5 ∣ p(5n + 4)`.
* `TauCeti.seven_dvd_card_partition`: `7 ∣ p(7n + 5)`.

## Proof

Ramanujan's argument, read in `𝔽_ℓ⟦X⟧`. Write `Π` for the partition series and `E` for the Euler
product, so `Π E = 1`, and let `J = E³` be Jacobi's series. Then `Π = Π^ℓ E^{ℓ-1}`, and since
`Π^ℓ` is a series in `X^ℓ` over `𝔽_ℓ`, the Cartier operator extracting the coefficients at
`ℓ n + r` gives `C(Π) = Π · C(E^{ℓ-1})` (`PowerSeries.cartier_pow_card_mul`). It remains to see
that `E^{ℓ-1}` has no coefficients in the residue class `r`:

* For `ℓ = 5`, `E⁴ = J E`. A product of terms `X^{m(m+1)/2}` of `J` and `X^{k(3k-1)/2}` of `E`
  lands at an exponent `≡ 4 (mod 5)` only when `(2m + 1)² ≡ -3 (6k - 1)² (mod 5)`, forcing
  `5 ∣ 2m + 1`, so the weight `(-1)ᵐ (2m + 1)` of that term of `J` vanishes.
* For `ℓ = 7`, `E⁶ = J²`, and two triangular exponents sum to `≡ 5 (mod 7)` only when
  `(2a + 1)² + (2b + 1)² ≡ 0 (mod 7)`, forcing `7 ∣ 2a + 1` since `-1` is not a square mod `7`.

The residue computations are finite checks in `ZMod 5` and `ZMod 7`.

## References

* S. Ramanujan, *Some properties of p(n), the number of partitions of n*, Proc. Cambridge Philos.
  Soc. 19 (1919), 207–210.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Chapter XIX.
-/

public section

open Finset PowerSeries

namespace TauCeti

/-- Modulo `5`, a triangular number `m (m + 1) / 2` plus a pentagonal number is `≡ 4` only when
`2 m + 1 ≡ 0`. -/
private theorem two_mul_add_one_eq_zero_five {m i j n : ℕ} {k : ℤ} (hi : m * (m + 1) / 2 = i)
    (hj : pentagonal k = j) (hn : i + j = 5 * n + 4) : (2 * m + 1 : ZMod 5) = 0 := by
  have h1 : (2 * i : ℤ) = m * (m + 1) := by
    exact_mod_cast hi ▸ Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
  have h2 : (2 * j : ℤ) = k * (3 * k - 1) := hj ▸ two_mul_natCast_pentagonal k
  have key : ∀ a b c d : ZMod 5, 2 * c = a * (a + 1) → 2 * d = b * (3 * b - 1) → c + d = 4 →
      2 * a + 1 = 0 := by decide
  refine key m k i j (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h1)
    (by simpa using congrArg (Int.cast : ℤ → ZMod 5) h2) ?_
  have := congrArg (Nat.cast : ℕ → ZMod 5) hn
  push_cast at this
  rw [this, show (5 : ZMod 5) = 0 from rfl]
  ring

/-- Modulo `7`, two triangular numbers `a (a + 1) / 2` and `b (b + 1) / 2` sum to `≡ 5` only when
`2 a + 1 ≡ 0`. -/
private theorem two_mul_add_one_eq_zero_seven {a b i j n : ℕ} (hi : a * (a + 1) / 2 = i)
    (hj : b * (b + 1) / 2 = j) (hn : i + j = 7 * n + 5) : (2 * a + 1 : ZMod 7) = 0 := by
  have key : ∀ x y c d : ZMod 7, 2 * c = x * (x + 1) → 2 * d = y * (y + 1) → c + d = 5 →
      2 * x + 1 = 0 := by decide
  have h1 := hi ▸ Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self a)
  have h2 := hj ▸ Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self b)
  refine key a b i j (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 7) h1)
    (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 7) h2) ?_
  have := congrArg (Nat.cast : ℕ → ZMod 7) hn
  push_cast at this
  rw [this, show (7 : ZMod 7) = 0 from rfl]
  ring

/-- If `Π = Π^p F` over `ZMod p` and the coefficients of `F` at `p n + r` vanish, then `p`
divides every `p(p n + r)`. -/
private theorem dvd_card_partition_of_cartier {p r : ℕ} [Fact p.Prime] (hr : r < p)
    {F : (ZMod p)⟦X⟧} (hP : partitionSeries (ZMod p) = partitionSeries (ZMod p) ^ p * F)
    (hF : cartier (ZMod p) p r F = 0) (n : ℕ) : p ∣ Fintype.card (p * n + r).Partition := by
  have hc := cartier_pow_card_mul (K := ZMod p) r (by rwa [ZMod.card]) (partitionSeries _) F
  rw [ZMod.card, ← hP, hF, mul_zero] at hc
  simpa [ZMod.natCast_eq_zero_iff] using congrArg (coeff n) hc

/-- **Ramanujan's congruence modulo `5`**: `p(5n + 4) ≡ 0 (mod 5)`. -/
theorem five_dvd_card_partition (n : ℕ) : 5 ∣ Fintype.card (5 * n + 4).Partition := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine dvd_card_partition_of_cartier (F := jacobiCubeSeries _ * pentagonalSeries _)
    (by norm_num) ?_ ?_ n
  · rw [← pentagonalSeries_pow_three]
    linear_combination (-(partitionSeries (ZMod 5) *
      (partitionSeries (ZMod 5) * pentagonalSeries (ZMod 5) + 1) *
      (partitionSeries (ZMod 5) ^ 2 * pentagonalSeries (ZMod 5) ^ 2 + 1))) *
      partitionSeries_mul_pentagonalSeries (ZMod 5)
  · ext n
    rw [coeff_cartier, coeff_mul, map_zero]
    refine sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
    rw [mem_antidiagonal] at hij
    by_contra hne
    obtain ⟨m, hm, hm0⟩ := exists_of_coeff_jacobiCubeSeries_ne_zero (left_ne_zero_of_mul hne)
    obtain ⟨k, hk⟩ := not_not.1 <|
      (not_congr (coeff_pentagonalSeries_eq_zero_iff (ZMod 5))).1 (right_ne_zero_of_mul hne)
    exact hm0 (two_mul_add_one_eq_zero_five hm hk hij)

/-- **Ramanujan's congruence modulo `7`**: `p(7n + 5) ≡ 0 (mod 7)`. -/
theorem seven_dvd_card_partition (n : ℕ) : 7 ∣ Fintype.card (7 * n + 5).Partition := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine dvd_card_partition_of_cartier (F := jacobiCubeSeries _ * jacobiCubeSeries _)
    (by norm_num) ?_ ?_ n
  · rw [← pentagonalSeries_pow_three]
    linear_combination (-(partitionSeries (ZMod 7) *
      (partitionSeries (ZMod 7) * pentagonalSeries (ZMod 7) + 1) *
      (partitionSeries (ZMod 7) ^ 2 * pentagonalSeries (ZMod 7) ^ 2 +
        partitionSeries (ZMod 7) * pentagonalSeries (ZMod 7) + 1) *
      (partitionSeries (ZMod 7) ^ 2 * pentagonalSeries (ZMod 7) ^ 2 -
        partitionSeries (ZMod 7) * pentagonalSeries (ZMod 7) + 1))) *
      partitionSeries_mul_pentagonalSeries (ZMod 7)
  · ext n
    rw [coeff_cartier, coeff_mul, map_zero]
    refine sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
    rw [mem_antidiagonal] at hij
    by_contra hne
    obtain ⟨a, ha, ha0⟩ := exists_of_coeff_jacobiCubeSeries_ne_zero (left_ne_zero_of_mul hne)
    obtain ⟨b, hb, -⟩ := exists_of_coeff_jacobiCubeSeries_ne_zero (right_ne_zero_of_mul hne)
    exact ha0 (two_mul_add_one_eq_zero_seven ha hb hij)

end TauCeti
