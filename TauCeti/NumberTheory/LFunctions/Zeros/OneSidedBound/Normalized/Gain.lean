/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ChainPrimeGain
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrimeAdicGain

/-!
# The local norm of a theta chain's normalizing factor

For `0 < X`, `0 ≤ a`, and weights between `a / X` and `a`, the chain gain vanishes outside
nonsplit primes below `X`. At any prime where the loss also vanishes if the prime is outside
this set and is not the level prime, the norm formula holds without a membership conditional.
A negative rounded net gain at the level prime is included in the same formula.

This is the arithmetic specialization of `New.Data.norm_invGainFactor` in
`grh/src/New/Reduction/ShortAndEnough.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

namespace TauCeti.OneSidedBound

/-- Outside the small nonsplit primes and the level prime, the rounded net gain vanishes
when the loss is zero at that prime, `0 < X`, `0 ≤ a`, and the weights lie in `[a / X, a]`. -/
theorem floor_chainPrimeGain_sub_loss_eq_zero_of_notMem {ι : Type*} [Fintype ι]
    (d : ℕ) [Fact d.Prime] (N : Nat.Primes) {X A m k : ℕ} (S : Finset ι)
    {a : ℝ} (κ : ι → ℝ) (next : ℕ → ι → ι) (loss : Nat.Primes → ℝ) {p : Nat.Primes}
    (hp : p ∉ insert N (smallNonsplitPrimes d X)) (hloss : loss p = 0)
    (hX : 0 < X) (ha : 0 ≤ a) (hκ : ∀ σ, a / X ≤ κ σ) (hκ' : ∀ σ, κ σ ≤ a) :
    ⌊chainPrimeGain d A m k S a κ next p.val - loss p⌋ = 0 := by
  have hsmall : p ∉ smallNonsplitPrimes d X := fun h ↦ hp (Finset.mem_insert_of_mem h)
  rw [chainPrimeGain_eq_zero_of_notMem_smallNonsplitPrimes d hsmall hX ha hκ hκ',
    hloss, sub_zero, Int.floor_zero]

end TauCeti.OneSidedBound

namespace TauCeti.PrimePadicIso

open OneSidedBound

/-- For `0 < X`, `0 ≤ a`, and weights between `a / X` and `a`, the local norm of the
chain's normalizing scalar is the prime raised to `⌊gain - loss⌋`. If the embedding's prime
is outside the small nonsplit primes and is not the level prime, its loss must be zero. -/
theorem norm_iso_inverseGainFactor_of_chainPrimeGain (w : PrimePadicIso)
    {ι : Type*} [Fintype ι] (d : ℕ) [Fact d.Prime] (N : Nat.Primes) {X A m k : ℕ} (S : Finset ι)
    {a : ℝ} (κ : ι → ℝ) (next : ℕ → ι → ι) (loss : Nat.Primes → ℝ)
    (hX : 0 < X) (ha : 0 ≤ a) (hκ : ∀ σ, a / X ≤ κ σ) (hκ' : ∀ σ, κ σ ≤ a)
    (hloss : let p : Nat.Primes := ⟨w.prime, w.fact_prime.out⟩
      p ∉ insert N (smallNonsplitPrimes d X) → loss p = 0) :
    let gain : Nat.Primes → ℝ := fun p ↦ chainPrimeGain d A m k S a κ next p.val
    let p : Nat.Primes := ⟨w.prime, w.fact_prime.out⟩
    ‖w.iso ((insert N (smallNonsplitPrimes d X)).inverseGainFactor gain loss : ℚ)‖ =
      (w.prime : ℝ) ^ ⌊gain p - loss p⌋ := by
  intro gain _
  exact w.norm_iso_inverseGainFactor_of_floor_sub_eq_zero _ gain loss fun hp ↦
    floor_chainPrimeGain_sub_loss_eq_zero_of_notMem d N S κ next loss hp (hloss hp) hX ha hκ hκ'

end TauCeti.PrimePadicIso
