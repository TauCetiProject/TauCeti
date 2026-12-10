/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.Specialization
public import TauCeti.Examples.NumberTheory.Hypergeometric.CyclotomicData
import Mathlib.Tactic.NormNum.Prime

/-!
# Examples of specialization cusps and good and tame primes

For the Legendre datum, `t = -3` approaches the zero cusp at the tame prime `3` and is good
at `5`. The parameters `8` and `1/7` approach the one and infinity cusps at `7`.
The prime `2` stays wild even when a cusp occurs. The special parameter `1` has no tame primes.

These examples also exercise inversion and the exchange of the two cyclotomic multisets.
-/

public section

namespace TauCeti.Hypergeometric.Examples

-- A positive valuation approaches zero, rather than infinity.
example : cuspAt (-3) 3 = some .zero ∧ legendre.IsTame (-3) 3 := by
  have hc : cuspAt (-3) 3 = some .zero := by
    rw [cuspAt_eq_some_zero_iff]
    have hv : padicValRat 3 3 = 1 := padicValRat.self (by decide)
    norm_num [hv]
  refine ⟨hc, ?_⟩
  rw [CyclotomicData.isTame_iff_cuspAt_ne_none]
  simp [hc, CyclotomicData.isWild_iff_mem, wildPrimes_legendre, Nat.prime_three]

example : legendre.IsGood (-3) 5 ∧ legendre.swap.IsGood ((-3 : ℚ)⁻¹) 5 := by
  have hg : legendre.IsGood (-3) 5 := by
    rw [CyclotomicData.isGood_iff]
    have h3 : padicValRat 5 3 = 0 := by
      simpa [multiplicity_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 3)] using
        (padicValRat.of_nat (p := 5) (n := 3))
    have h4 : padicValRat 5 4 = 0 := by
      simpa [multiplicity_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 4)] using
        (padicValRat.of_nat (p := 5) (n := 4))
    norm_num [CyclotomicData.isWild_iff_mem, wildPrimes_legendre, h3, h4]
  exact ⟨hg, by simpa only [CyclotomicData.isGood_swap, CyclotomicData.isGood_inv] using hg⟩

-- Positive valuation of `t - 1`, with `t` a unit, approaches one.
example : cuspAt 8 7 = some .one := by
  rw [cuspAt_eq_some_one_iff]
  have h7 : padicValRat 7 7 = 1 := padicValRat.self (by decide)
  have h8 : padicValRat 7 8 = 0 := by
    simpa [multiplicity_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 8)] using
      (padicValRat.of_nat (p := 7) (n := 8))
  norm_num [h7, h8]

example : legendre.IsTame 8 7 := by
  rw [CyclotomicData.isTame_iff]
  have hv : padicValRat 7 7 = 1 := padicValRat.self (by decide)
  norm_num [CyclotomicData.isWild_iff_mem, wildPrimes_legendre, hv]

-- A denominator divisible by the prime approaches infinity.
example : cuspAt (1 / 7) 7 = some .inf := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hv : padicValRat 7 7 = 1 := padicValRat.self (by decide)
  rw [cuspAt_eq_some_inf_iff, one_div, padicValRat.inv, hv]
  norm_num

example : legendre.IsTame (1 / 7) 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [CyclotomicData.isTame_iff]
  have h7 : padicValRat 7 7 = 1 := padicValRat.self (by decide)
  have hv : padicValRat 7 (1 / 7) = -1 := by
    rw [one_div, padicValRat.inv, h7]
  norm_num [CyclotomicData.isWild_iff_mem, wildPrimes_legendre, hv]

-- Wildness takes precedence over a cusp condition.
example : cuspAt 2 2 = some .zero ∧ ¬ legendre.IsTame 2 2 ∧ ¬ legendre.IsGood 2 2 := by
  have hv : padicValRat 2 2 = 1 := padicValRat.self (by decide)
  norm_num [cuspAt_eq_some_zero_iff, hv,
    CyclotomicData.isTame_iff_cuspAt_ne_none, CyclotomicData.isGood_iff_cuspAt_eq_none,
    CyclotomicData.isWild_iff_mem, wildPrimes_legendre]

example : legendre.IsGood 1 5 ∧ ¬ legendre.IsTame 1 5 := by
  simp [CyclotomicData.isWild_iff_mem, wildPrimes_legendre, Nat.prime_five]

-- The totalized parameter zero is formally good here; trace theorems must exclude it.
example : cuspAt 0 5 = none ∧ legendre.IsGood 0 5 := by
  simp [CyclotomicData.isGood_iff_cuspAt_eq_none, CyclotomicData.isWild_iff_mem,
    wildPrimes_legendre, Nat.prime_five]

end TauCeti.Hypergeometric.Examples
