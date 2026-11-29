/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ChainPrimeGain
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.NormalizationBudget
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrimeAdicGain

/-!
# The local norm of a theta chain's normalizing factor

The gain is supported at nonsplit primes below the long cutoff, and the loss may also
be supported at the level prime. Thus the finite rational product over these primes
removes the rounded net gain at every prime-adic embedding, with no separate outside-support
case in the norm formula. A negative net gain at the level prime is included in the same formula.

This is the arithmetic specialization of `New.Data.norm_invGainFactor` in
`grh/src/New/Reduction/ShortAndEnough.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

namespace TauCeti.OneSidedBound

/-- At primes outside the small nonsplit set, the chain gain vanishes. This applies with any
truncation of the prime powers and any map assigning their partner places. -/
theorem chainPrimeGain_eq_zero_of_notMem_smallNonsplitPrimes {ι : Type*} [Fintype ι]
    (d : ℕ) [Fact d.Prime] {X A m k : ℕ} (S : Finset ι)
    {a : ℝ} (κ : ι → ℝ) (next : ℕ → ι → ι) {p : Nat.Primes}
    (hp : p ∉ smallNonsplitPrimes d X) (hX : 0 < X) (ha : 0 ≤ a)
    (hκ : ∀ σ, a / X ≤ κ σ) (hκ' : ∀ σ, κ σ ≤ a) :
    chainPrimeGain d A m k S a κ next p.val = 0 := by
  by_cases hsplit : legendreSym d p.val = 1
  · exact chainPrimeGain_eq_zero_of_legendreSym_eq_one d hsplit
  · have hlarge : X ≤ p.val := not_lt.mp fun hlt ↦ hp (mem_smallNonsplitPrimes.mpr ⟨hlt, hsplit⟩)
    exact chainPrimeGain_eq_zero_of_le d (Nat.cast_le.mpr hlarge) (Nat.cast_pos.mpr hX)
      ha hκ hκ'

end TauCeti.OneSidedBound

namespace TauCeti.PrimePadicIso

open OneSidedBound

/-- The norm of the chain's normalizing scalar at a prime-adic embedding is the prime raised to
`⌊gain - loss⌋`. The rational product only uses the small nonsplit primes and the level prime,
but the same exponent formula applies even outside this finite set, where the loss vanishes. -/
theorem norm_iso_inverseGainFactor_of_chainPrimeGain (w : PrimePadicIso) {ι : Type*} [Fintype ι]
    (d : ℕ) [Fact d.Prime] (N : Nat.Primes) {X A m k : ℕ} (S : Finset ι)
    {a : ℝ} (κ : ι → ℝ) (next : ℕ → ι → ι) (loss : Nat.Primes → ℝ)
    (hX : 0 < X) (ha : 0 ≤ a) (hκ : ∀ σ, a / X ≤ κ σ) (hκ' : ∀ σ, κ σ ≤ a)
    (hloss : ∀ p ∉ insert N (smallNonsplitPrimes d X), loss p = 0) :
    let gain : Nat.Primes → ℝ := fun p ↦ chainPrimeGain d A m k S a κ next p.val
    let p : Nat.Primes := ⟨w.prime, w.fact_prime.out⟩
    ‖w.iso ((insert N (smallNonsplitPrimes d X)).inverseGainFactor gain loss : ℚ)‖ =
      (w.prime : ℝ) ^ ⌊gain p - loss p⌋ := by
  intro gain p
  rw [map_ratCast, PadicAlgCl.norm_ratCast_inverseGainFactor]
  split_ifs with hp
  · rfl
  · have hsmall : p ∉ smallNonsplitPrimes d X := fun h ↦ hp (Finset.mem_insert_of_mem h)
    have hgain : gain p = 0 :=
      chainPrimeGain_eq_zero_of_notMem_smallNonsplitPrimes d S κ next hsmall hX ha hκ hκ'
    rw [hgain, hloss p hp, sub_zero, Int.floor_zero, zpow_zero]

end TauCeti.PrimePadicIso
