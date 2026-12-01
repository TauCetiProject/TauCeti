/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DivisibilityNormalization
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrimeAdicGain
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# The level-prime factor in theta-lift normalization

The selected level prime lies beyond the second prime-sum cutoff, so there is no
prime-sum gain at this prime. Its factor in the rational normalization consequently only
clears denominators. In particular the full level loss, which is an integer, requires no
rounding: the local norm test is exactly the original bound by the corresponding power
of the level prime.

The level-prime case follows `New.Data.exists_colengthDvd_gaugeLe_compositeLift`
and the normalization follows `New.Data.invGainFactor`, in
`New/UpperBound/Divisibility/LocalDivisibility.lean` and
`New/Reduction/ShortAndEnough.lean`, respectively, of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New
-/

public section

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The selected level prime is strictly beyond the second prime-sum cutoff. -/
theorem secondCutoff_lt_levelPrime : D.x₁ < D.N := by
  have hxb := (le_self_pow₀ (Nat.one_le_of_lt D.x₁_pos) (by decide : 10 ^ 6 ≠ 0)).trans
    D.pow_x₁_le_b
  have hb : 1 < D.b := Nat.one_lt_cast.mp <|
    (Real.log_pos_iff (Nat.cast_nonneg D.b)).mp (by linarith [D.sixty_four_le_log_b])
  exact hxb.trans_lt ((lt_self_pow₀ hb (by decide : 1 < 101)).trans_le D.pow_101_le_level)

/-- The level prime does not occur among the small nonsplit primes, since it is beyond
the second cutoff. -/
@[simp] theorem levelPrime_notMem_smallNonsplitPrimes :
    (⟨D.N, D.prime_N⟩ : Nat.Primes) ∉ smallNonsplitPrimes P.d D.x₁ := by
  intro h
  exact D.secondCutoff_lt_levelPrime.not_gt (mem_smallNonsplitPrimes.mp h).1

/-- The local prime-sum gain is zero at the selected level prime. -/
@[simp] theorem primeGain_levelPrime : D.primeGain ⟨D.N, D.prime_N⟩ = 0 :=
  D.primeGain_eq_zero_of_notMem_smallNonsplitPrimes D.levelPrime_notMem_smallNonsplitPrimes

/-- Separate the level-prime denominator clearing from the product at the small nonsplit
primes. If the level loss is an integer, the first factor is exactly that power of `N`. -/
theorem inverseGainFactor_eq_levelPrime_mul (loss : Nat.Primes → ℝ) :
    D.inverseGainFactor loss =
      (D.N : ℚ) ^ ⌈loss ⟨D.N, D.prime_N⟩⌉ *
        (smallNonsplitPrimes P.d D.x₁).inverseGainFactor D.primeGain loss := by
  let N : Nat.Primes := ⟨D.N, D.prime_N⟩
  let S := smallNonsplitPrimes P.d D.x₁
  let f (p : Nat.Primes) : ℚ := (p.val : ℚ) ^ (-⌊D.primeGain p - loss p⌋)
  have h := Finset.prod_insert (f := f) (s := S) (a := N)
    D.levelPrime_notMem_smallNonsplitPrimes
  rw [D.inverseGainFactor_def, Finset.inverseGainFactor_def]
  refine h.trans ?_
  simp only [f, N, S, D.primeGain_levelPrime, zero_sub, Int.floor_neg, neg_neg,
    Finset.inverseGainFactor_def]

/-- A normalized coefficient is integral at the level prime exactly when its local norm
is bounded by that prime raised to the ceiling of its loss. No loss at another prime
enters this test. -/
theorem inverseGainFactor_mul_mem_integers_iff_of_levelPrime
    (ι : PrimePadicIso) (hι : ι.prime = D.N) (loss : Nat.Primes → ℝ) {z : ℂ} :
    ((D.inverseGainFactor loss : ℚ) : ℂ) * z ∈ ι.integers ↔
      ‖ι.iso z‖ ≤ (D.N : ℝ) ^ ⌈loss ⟨D.N, D.prime_N⟩⌉ := by
  have hindex : (⟨ι.prime, ι.fact_prime.out⟩ : Nat.Primes) = ⟨D.N, D.prime_N⟩ :=
    Subtype.ext hι
  have h := ι.inverseGainFactor_mul_mem_integers_iff
    (insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁)) D.primeGain loss
    (z := z)
  dsimp only at h
  rw [D.inverseGainFactor_def]
  refine h.trans ?_
  have hmem : (⟨ι.prime, ι.fact_prime.out⟩ : Nat.Primes) ∈
      insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁) :=
    hindex ▸ Finset.mem_insert_self _ _
  refine (Iff.of_eq (congrArg (fun t : ℝ ↦ ‖ι.iso z‖ ≤ t) (ite_eq_left hmem))).trans ?_
  rw [hindex, D.primeGain_levelPrime]
  simp only [zero_sub, Int.floor_neg, neg_neg, hι]

/-- The full allowed loss `2 * m * f * b` is already integral, so the exact level-prime
norm threshold has that natural exponent, with `m = 2 ^ D.e` and `f` the place count. -/
theorem inverseGainFactor_allowedLoss_mul_mem_integers_iff_of_levelPrime
    (ι : PrimePadicIso) (hι : ι.prime = D.N) {z : ℂ} :
    let f := Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ
    let loss (p : Nat.Primes) := allowedLoss P.d D.x₁ (2 ^ D.e) D.N f (x * D.b) D.b p.val
    ((D.inverseGainFactor loss : ℚ) : ℂ) * z ∈ ι.integers ↔
      ‖ι.iso z‖ ≤ (D.N : ℝ) ^ (2 * 2 ^ D.e * f * D.b) := by
  dsimp only
  rw [D.inverseGainFactor_mul_mem_integers_iff_of_levelPrime ι hι]
  let f := Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ
  have hcast : allowedLoss P.d D.x₁ (2 ^ D.e) D.N f (x * D.b) D.b D.N =
      ((2 * 2 ^ D.e * f * D.b : ℕ) : ℝ) := by
    rw [allowedLoss_levelPrime _ _ _ _ _ D.prime_N (Or.inr D.secondCutoff_lt_levelPrime.le)]
    push_cast
    rfl
  rw [hcast, Int.ceil_natCast, zpow_natCast]

end TauCeti.OneSidedBound.AdmissibleData
