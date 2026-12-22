/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Congruence
public import TauCeti.RingTheory.QCalculus.Jacobi.Cube

/-!
# Ramanujan's partition congruences modulo `5` and `7`

For every `n`, the number of partitions satisfies `p(5n + 4) ≡ 0 (mod 5)` and
`p(7n + 5) ≡ 0 (mod 7)`.

## Main results

* `TauCeti.five_dvd_card_partition_five_mul_add_four`: `5 ∣ p(5n + 4)`.
* `TauCeti.seven_dvd_card_partition_seven_mul_add_five`: `7 ∣ p(7n + 5)`.
* `TauCeti.five_dvd_two_mul_add_one_of_triangular_add_pentagonal_eq`,
  `TauCeti.seven_dvd_two_mul_add_one_of_triangular_add_triangular_eq`: the residue computations
  behind both congruences, which also drive the vanishing crank dissections.

## Proof

Ramanujan's argument, read in `𝔽_ℓ⟦X⟧`. Write `Π` for the partition series
(`Nat.Partition.partCountGenFun 1`) and `E` for the Euler product, so `Π E = 1`, and let `J = E³`
be Jacobi's series. Then `Π = Π^ℓ E^{ℓ-1}`, and since
`Π^ℓ` is a series in `X^ℓ` over `𝔽_ℓ`, the Cartier operator extracting the coefficients at
`ℓ n + r` gives `C(Π) = Π · C(E^{ℓ-1})` (`PowerSeries.cartier_pow_card_mul`, packaged as
`TauCeti.dvd_card_partition_mul_add_of_cartier_eq_zero`). It remains to see
that `E^{ℓ-1}` has no coefficients in the residue class `r`:

* For `ℓ = 5`, `E⁴ = J E`. A product of terms `X^{m(m+1)/2}` of `J` and `X^{k(3k-1)/2}` of `E`
  lands at an exponent `≡ 4 (mod 5)` only when `3 (2m + 1)² + (6k - 1)² ≡ 0 (mod 5)`, forcing
  `5 ∣ 2m + 1` since `-3` is not a square mod `5`, so the weight `(-1)ᵐ (2m + 1)` of that term of
  `J` vanishes.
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

/-- Reducing `i + j = ℓ n + r` modulo `ℓ` gives `i + j = r` in `ZMod ℓ`. -/
private theorem natCast_add_eq_of_add_eq_mul_add {ℓ i j n r : ℕ} (hn : i + j = ℓ * n + r) :
    (i + j : ZMod ℓ) = r := by
  have := congrArg (Nat.cast : ℕ → ZMod ℓ) hn
  push_cast at this
  rwa [ZMod.natCast_self, zero_mul, zero_add] at this

/-- A triangular number `m (m + 1) / 2` plus a pentagonal number is `≡ 4 (mod 5)` only when
`5 ∣ 2 m + 1`, since then `3 (2 m + 1) ^ 2 + (6 k - 1) ^ 2 ≡ 0 (mod 5)` and `-3` is not a square
modulo `5`. -/
theorem five_dvd_two_mul_add_one_of_triangular_add_pentagonal_eq {m n : ℕ} {k : ℤ}
    (h : m * (m + 1) / 2 + pentagonal k = 5 * n + 4) : 5 ∣ 2 * m + 1 := by
  generalize hi : m * (m + 1) / 2 = i at h
  generalize hj : pentagonal k = j at h
  have h1 : (2 * i : ℤ) = m * (m + 1) := by
    exact_mod_cast hi ▸ Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
  have h2 : (2 * j : ℤ) = k * (3 * k - 1) := hj ▸ two_mul_natCast_pentagonal k
  have key : ∀ a b c d : ZMod 5, 2 * c = a * (a + 1) → 2 * d = b * (3 * b - 1) → c + d = 4 →
      2 * a + 1 = 0 := by decide
  rw [← ZMod.natCast_eq_zero_iff]
  exact_mod_cast key m k i j (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h1)
    (by simpa using congrArg (Int.cast : ℤ → ZMod 5) h2)
    (by simpa using natCast_add_eq_of_add_eq_mul_add h)

/-- Two triangular numbers `a (a + 1) / 2` and `b (b + 1) / 2` sum to `≡ 5 (mod 7)` only when
`7 ∣ 2 a + 1`, since then `(2 a + 1) ^ 2 + (2 b + 1) ^ 2 ≡ 0 (mod 7)` and `-1` is not a square
modulo `7`. -/
theorem seven_dvd_two_mul_add_one_of_triangular_add_triangular_eq {a b n : ℕ}
    (h : a * (a + 1) / 2 + b * (b + 1) / 2 = 7 * n + 5) : 7 ∣ 2 * a + 1 := by
  generalize hi : a * (a + 1) / 2 = i at h
  generalize hj : b * (b + 1) / 2 = j at h
  have key : ∀ x y c d : ZMod 7, 2 * c = x * (x + 1) → 2 * d = y * (y + 1) → c + d = 5 →
      2 * x + 1 = 0 := by decide
  have h1 := hi ▸ Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self a)
  have h2 := hj ▸ Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self b)
  rw [← ZMod.natCast_eq_zero_iff]
  exact_mod_cast key a b i j (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 7) h1)
    (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 7) h2)
    (by simpa using natCast_add_eq_of_add_eq_mul_add h)

/-- **Ramanujan's congruence modulo `5`**: `p(5n + 4) ≡ 0 (mod 5)`. -/
theorem five_dvd_card_partition_five_mul_add_four (n : ℕ) :
    5 ∣ Fintype.card (5 * n + 4).Partition := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine dvd_card_partition_mul_add_of_cartier_eq_zero (by norm_num) ?_ n
  -- `E⁴ = J E`; every product of a term of `J` and a term of `E` at an exponent `5 n + 4` has
  -- coefficient zero in `ZMod 5`, because the weight `2 m + 1` of its `J`-term vanishes there.
  have hexp : 5 - 1 = 3 + 1 := by norm_num
  rw [hexp, pow_succ, pentagonalSeries_pow_three]
  refine cartier_mul_eq_zero_of_forall fun i j n hij hi hj ↦ ?_
  obtain ⟨m, hm, hm0⟩ := exists_triangular_eq_of_coeff_jacobiCubeSeries_ne_zero hi
  obtain ⟨k, hk⟩ := not_not.1 <| (not_congr (coeff_pentagonalSeries_eq_zero_iff (ZMod 5))).1 hj
  refine hm0 ?_
  exact_mod_cast (ZMod.natCast_eq_zero_iff _ 5).2
    (five_dvd_two_mul_add_one_of_triangular_add_pentagonal_eq (hm ▸ hk ▸ hij))

/-- **Ramanujan's congruence modulo `7`**: `p(7n + 5) ≡ 0 (mod 7)`. -/
theorem seven_dvd_card_partition_seven_mul_add_five (n : ℕ) :
    7 ∣ Fintype.card (7 * n + 5).Partition := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  refine dvd_card_partition_mul_add_of_cartier_eq_zero (by norm_num) ?_ n
  -- `E⁶ = J²`; every product of two terms of `J` at an exponent `7 n + 5` has coefficient zero in
  -- `ZMod 7`, because the weight `2 a + 1` of its first factor vanishes there.
  have hexp : 7 - 1 = 3 + 3 := by norm_num
  rw [hexp, pow_add, pentagonalSeries_pow_three]
  refine cartier_mul_eq_zero_of_forall fun i j n hij hi hj ↦ ?_
  obtain ⟨a, ha, ha0⟩ := exists_triangular_eq_of_coeff_jacobiCubeSeries_ne_zero hi
  obtain ⟨b, hb, -⟩ := exists_triangular_eq_of_coeff_jacobiCubeSeries_ne_zero hj
  refine ha0 ?_
  exact_mod_cast (ZMod.natCast_eq_zero_iff _ 7).2
    (seven_dvd_two_mul_add_one_of_triangular_add_triangular_eq (ha ▸ hb ▸ hij))

end TauCeti
