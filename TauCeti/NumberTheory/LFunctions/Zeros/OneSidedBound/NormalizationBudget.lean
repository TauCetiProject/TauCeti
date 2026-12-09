/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.GainFactor
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AllowedLoss
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SmallNonsplitPrimes

/-!
# The logarithmic budget for prime-gain normalization

In a chain of theta lifts, the inverse gain factor removes the net local gains at the
small nonsplit primes and at the level prime. A pointwise bound by the allowed losses
pays for the loss term in the real logarithm of this factor. The remaining rounding
cost is bounded by Chebyshev's `θ` at the second cutoff plus the logarithm of the level.

This is the loss-budget step in `New.Data.log_invGainFactor_le` in
`grh/src/New/Reduction/ShortAndEnough.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean
-/

public section

open Finset

namespace TauCeti.OneSidedBound

/-- Pointwise allowed-loss bounds on a finite set of primes imply the total logarithmic
loss budget `f * (x * b) * log b ^ 3` on that set. -/
theorem sum_loss_mul_log_le_of_le_allowedLoss (d : ℕ) [Fact d.Prime] (S : Finset Nat.Primes)
    {X m N f x b : ℕ} (loss : Nat.Primes → ℝ) (hb : 64 ≤ Real.log b)
    (hscale : Real.log X ^ 6 ≤ Real.log b) (hm : m ^ 2 ≤ 4 * x)
    (hN : Real.log N ≤ 30 * m * Real.log b)
    (hloss : ∀ p ∈ S, loss p ≤ allowedLoss d X m N f (x * b) b p.val) :
    ∑ p ∈ S, loss p * Real.log p.val ≤ (f : ℝ) * (x * b : ℕ) * Real.log b ^ 3 := by
  let e : Nat.Primes ↪ ℕ := Function.Embedding.subtype Nat.Prime
  calc
    _ ≤ ∑ p ∈ S, allowedLoss d X m N f (x * b) b p.val * Real.log p.val :=
      sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hloss p hp) (Real.log_natCast_nonneg _)
    _ = ∑ n ∈ S.map e, allowedLoss d X m N f (x * b) b n * Real.log n :=
      (sum_map S e (fun n ↦ allowedLoss d X m N f (x * b) b n * Real.log n)).symm
    _ ≤ _ := sum_allowedLoss_mul_log_le d (S.map e) hb hscale hm hN

/-- If each loss in the normalizing product is bounded by the allowed loss for the chain,
its total contribution to the real logarithm costs at most `f * (x * b) * log b ^ 3`.
The rounding cost is kept separate, bounded by `θ(X) + log N`, so this estimate does not
require a lower bound on the level prime or that it be outside the small-prime set.
The sum of gains includes the level prime, which contributes zero if its gain vanishes. -/
theorem log_inverseGainFactor_le_of_le_allowedLoss (d : ℕ) [Fact d.Prime] (N : Nat.Primes)
    {X m f x b : ℕ} (gain loss : Nat.Primes → ℝ) (hb : 64 ≤ Real.log b)
    (hscale : Real.log X ^ 6 ≤ Real.log b) (hm : m ^ 2 ≤ 4 * x)
    (hN : Real.log N.val ≤ 30 * m * Real.log b)
    (hloss : ∀ p ∈ insert N (smallNonsplitPrimes d X),
      loss p ≤ allowedLoss d X m N.val f (x * b) b p.val) :
    Real.log ((insert N (smallNonsplitPrimes d X)).inverseGainFactor gain loss : ℝ) ≤
      -(∑ p ∈ insert N (smallNonsplitPrimes d X), gain p * Real.log p.val) +
        (f : ℝ) * (x * b : ℕ) * Real.log b ^ 3 + Chebyshev.theta X + Real.log N.val := by
  let S := insert N (smallNonsplitPrimes d X)
  have hbudget := sum_loss_mul_log_le_of_le_allowedLoss d S loss hb hscale hm hN hloss
  have hprimes := (smallNonsplitPrimes d X).sum_insert_prime_log_le_theta_add_log N
    (fun p hp ↦ Nat.cast_le.mpr (mem_smallNonsplitPrimes.mp hp).1.le)
  rw [add_assoc (-(∑ p ∈ S, gain p * Real.log p.val) + _)]
  exact S.log_inverseGainFactor_le_of_subset gain loss Subset.rfl
    (fun _ hp h ↦ (h hp).elim) hbudget hprimes

end TauCeti.OneSidedBound
