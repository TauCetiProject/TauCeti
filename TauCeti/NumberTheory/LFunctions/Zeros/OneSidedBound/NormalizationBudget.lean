/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.GainFactor
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AllowedLoss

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

/-- The primes below `X` that are inert or ramified for the Legendre symbol modulo `d`. -/
def smallNonsplitPrimes (d : ℕ) [Fact d.Prime] (X : ℕ) : Finset Nat.Primes :=
  ((Nat.primesBelow X).filter fun p : ℕ ↦ legendreSym d p ≠ 1).subtype Nat.Prime

/-- A prime is in the normalization's small-prime set exactly when it is below the
cutoff and its Legendre symbol is not one. -/
@[simp] theorem mem_smallNonsplitPrimes {d : ℕ} [Fact d.Prime] {X : ℕ} {p : Nat.Primes} :
    p ∈ smallNonsplitPrimes d X ↔ p.val < X ∧ legendreSym d p.val ≠ 1 := by
  exact (Finset.mem_subtype (a := p)).trans (by simp [Nat.mem_primesBelow, p.property])

/-- When `A` covers the primes below `X`, a sum over the normalization primes can be
computed by filtering the natural-number primes up to `A`. -/
theorem sum_smallNonsplitPrimes_eq_sum_filter_primesLE {M : Type*} [AddCommMonoid M]
    (d : ℕ) [Fact d.Prime] {X A : ℕ} (hXA : X ≤ A + 1) (f : ℕ → M) :
    (∑ p ∈ smallNonsplitPrimes d X, f p.val) =
      ∑ p ∈ (Nat.primesLE A).filter (fun p : ℕ ↦ (p : ℝ) < X ∧ legendreSym d p ≠ 1), f p := by
  classical
  let e := Function.Embedding.subtype Nat.Prime
  have hmap : (smallNonsplitPrimes d X).map e =
      (Nat.primesLE A).filter (fun p : ℕ ↦ (p : ℝ) < X ∧ legendreSym d p ≠ 1) := by
    rw [smallNonsplitPrimes, Finset.subtype_map]
    ext p
    simp only [mem_filter, Nat.mem_primesBelow, Nat.mem_primesLE, Nat.cast_lt]
    grind
  exact (Finset.sum_map _ e f).symm.trans (congrArg (fun s ↦ ∑ p ∈ s, f p) hmap)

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
  let e : Nat.Primes ↪ ℕ := Function.Embedding.subtype Nat.Prime
  have hbudget : ∑ p ∈ S, loss p * Real.log p.val ≤ (f : ℝ) * (x * b : ℕ) * Real.log b ^ 3 :=
    calc
      _ ≤ ∑ p ∈ S, allowedLoss d X m N.val f (x * b) b p.val * Real.log p.val :=
        sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hloss p hp) (Real.log_natCast_nonneg _)
      _ = ∑ n ∈ S.map e, allowedLoss d X m N.val f (x * b) b n * Real.log n :=
        (sum_map S e (fun n ↦ allowedLoss d X m N.val f (x * b) b n * Real.log n)).symm
      _ ≤ _ := sum_allowedLoss_mul_log_le d (S.map e) hb hscale hm hN
  have hprimes := (smallNonsplitPrimes d X).sum_insert_prime_log_le_theta_add_log N
    (fun p hp ↦ Nat.cast_le.mpr (mem_smallNonsplitPrimes.mp hp).1.le)
  have hround := (log_inverseGainFactor_sub_mem_Icc S gain loss).2
  simp only [sub_mul, sum_sub_distrib] at hround
  linarith only [hbudget, hprimes, hround]

end TauCeti.OneSidedBound
