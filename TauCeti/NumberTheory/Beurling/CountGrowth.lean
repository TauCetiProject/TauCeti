/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.NumberTheory.Beurling.PrimeSystem
import TauCeti.Analysis.Normed.Group.SummableNormInvRpow

/-!
# Growth of the Beurling counting functions from convergence of the zeta series

Let `P` be a Beurling prime system and `σ` a real number for which the series
`S = ∑_a norm(a) ^ (-σ)` over the generalized integers converges. Then

`N_P(x) ≤ S x ^ σ` for every real `x ≥ 0`,

by Rankin's trick (`Summable.card_le_rpow_mul_tsum`): each generalized integer `a` of norm at
most `x` satisfies `1 ≤ x ^ σ norm(a) ^ (-σ)`. Since `π_P(x) ≤ N_P(x)`, the same bound holds for
the prime-counting function. In particular, if the series converges for every `σ > 1`, then
`N_P(x)` and `π_P(x)` are `O(x ^ (1 + ε))` for every `ε > 0`.

Convergence forces `σ > 0`: there are infinitely many generalized integers, all of norm at least
`1`.

## Main results

* `TauCeti.BeurlingPrimeSystem.pos_of_summable_integerNorm_rpow_neg`: convergence of
  `∑_a norm(a) ^ (-σ)` implies `σ > 0`.
* `TauCeti.BeurlingPrimeSystem.integerCount_le_tsum_mul_rpow`: `N_P(x) ≤ S x ^ σ`.
* `TauCeti.BeurlingPrimeSystem.primeCount_le_tsum_mul_rpow`: `π_P(x) ≤ S x ^ σ`.
* `TauCeti.BeurlingPrimeSystem.isBigO_integerCount_rpow`,
  `TauCeti.BeurlingPrimeSystem.isBigO_primeCount_rpow`: convergence at `σ` gives `O(x ^ σ)`.
* `TauCeti.BeurlingPrimeSystem.isBigO_integerCount_rpow_one_add`,
  `TauCeti.BeurlingPrimeSystem.isBigO_primeCount_rpow_one_add`: the `O(x ^ (1 + ε))` bounds when
  the series converges for every `σ > 1`.

## References

* G. Debruyne and J. Vindas, *On general prime number theorems with remainder*,
  arXiv:1601.05324, §2.1.
-/

public section

open Asymptotics Filter

namespace TauCeti

namespace BeurlingPrimeSystem

variable (P : BeurlingPrimeSystem) {σ x : ℝ}

/-- If `∑_a norm(a) ^ (-σ)` converges, then `σ > 0`: otherwise every term is at least `1`, and
there are infinitely many generalized integers. -/
theorem pos_of_summable_integerNorm_rpow_neg
    (hS : Summable fun a : ℕ →₀ ℕ ↦ P.integerNorm a ^ (-σ)) : 0 < σ := by
  by_contra hσ
  have hfin := hS.tendsto_cofinite_zero.eventually_lt_const zero_lt_one
  rw [Filter.eventually_cofinite] at hfin
  refine Set.infinite_univ (hfin.subset fun a _ ↦ ?_)
  rw [Set.mem_ofPred_eq, not_lt]
  exact Real.one_le_rpow (P.one_le_integerNorm a) (by linarith)

/-- **Counting growth from summability.** If `∑_a norm(a) ^ (-σ)` converges, then
`N_P(x) ≤ (∑_a norm(a) ^ (-σ)) x ^ σ` for every real `x ≥ 0`. -/
theorem integerCount_le_tsum_mul_rpow
    (hS : Summable fun a : ℕ →₀ ℕ ↦ P.integerNorm a ^ (-σ)) (hx : 0 ≤ x) :
    (P.integerCount x : ℝ) ≤ (∑' a : ℕ →₀ ℕ, P.integerNorm a ^ (-σ)) * x ^ σ := by
  have hσ := P.pos_of_summable_integerNorm_rpow_neg hS
  have hfin := P.finite_setOf_integerNorm_le x
  -- The summand in the form `‖norm(a)‖⁻¹ ^ σ` of the general counting lemma.
  have hterm (a : ℕ →₀ ℕ) : ‖P.integerNorm a‖⁻¹ ^ σ = P.integerNorm a ^ (-σ) := by
    rw [Real.norm_of_nonneg (P.integerNorm_pos a).le, Real.inv_rpow (P.integerNorm_pos a).le,
      Real.rpow_neg (P.integerNorm_pos a).le]
  have hS' : Summable fun a : ℕ →₀ ℕ ↦ ‖P.integerNorm a‖⁻¹ ^ σ := by
    simpa only [hterm] using hS
  have h := hS'.card_le_rpow_mul_tsum hσ.le hx (s := hfin.toFinset) fun a ha ↦
    ⟨(P.integerNorm_pos a).ne', by
      rw [Real.norm_of_nonneg (P.integerNorm_pos a).le]
      exact hfin.mem_toFinset.1 ha⟩
  rw [integerCount_eq_ncard, Set.ncard_eq_toFinset_card _ hfin, mul_comm]
  simpa only [hterm] using h

/-- If `∑_a norm(a) ^ (-σ)` converges, then `π_P(x) ≤ (∑_a norm(a) ^ (-σ)) x ^ σ` for every
real `x ≥ 0`. -/
theorem primeCount_le_tsum_mul_rpow
    (hS : Summable fun a : ℕ →₀ ℕ ↦ P.integerNorm a ^ (-σ)) (hx : 0 ≤ x) :
    (P.primeCount x : ℝ) ≤ (∑' a : ℕ →₀ ℕ, P.integerNorm a ^ (-σ)) * x ^ σ :=
  (Nat.cast_le.2 (P.primeCount_le_integerCount x)).trans (P.integerCount_le_tsum_mul_rpow hS hx)

/-- If `∑_a norm(a) ^ (-σ)` converges, then `N_P(x) = O(x ^ σ)` as `x → ∞`. -/
theorem isBigO_integerCount_rpow (hS : Summable fun a : ℕ →₀ ℕ ↦ P.integerNorm a ^ (-σ)) :
    (fun x : ℝ ↦ (P.integerCount x : ℝ)) =O[atTop] fun x ↦ x ^ σ := by
  refine IsBigO.of_bound (∑' a : ℕ →₀ ℕ, P.integerNorm a ^ (-σ)) ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
  exact P.integerCount_le_tsum_mul_rpow hS hx

/-- If `∑_a norm(a) ^ (-σ)` converges, then `π_P(x) = O(x ^ σ)` as `x → ∞`. -/
theorem isBigO_primeCount_rpow (hS : Summable fun a : ℕ →₀ ℕ ↦ P.integerNorm a ^ (-σ)) :
    (fun x : ℝ ↦ (P.primeCount x : ℝ)) =O[atTop] fun x ↦ x ^ σ := by
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_))
    (P.isBigO_integerCount_rpow hS)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact Nat.cast_le.2 (P.primeCount_le_integerCount x)

/-- If `∑_a norm(a) ^ (-σ)` converges for every `σ > 1`, then `N_P(x) = O(x ^ (1 + ε))` for
every `ε > 0`. -/
theorem isBigO_integerCount_rpow_one_add
    (hS : ∀ σ : ℝ, 1 < σ → Summable fun a : ℕ →₀ ℕ ↦ P.integerNorm a ^ (-σ)) {ε : ℝ}
    (hε : 0 < ε) : (fun x : ℝ ↦ (P.integerCount x : ℝ)) =O[atTop] fun x ↦ x ^ (1 + ε) :=
  P.isBigO_integerCount_rpow (hS (1 + ε) (by linarith))

/-- If `∑_a norm(a) ^ (-σ)` converges for every `σ > 1`, then `π_P(x) = O(x ^ (1 + ε))` for
every `ε > 0`. -/
theorem isBigO_primeCount_rpow_one_add
    (hS : ∀ σ : ℝ, 1 < σ → Summable fun a : ℕ →₀ ℕ ↦ P.integerNorm a ^ (-σ)) {ε : ℝ}
    (hε : 0 < ε) : (fun x : ℝ ↦ (P.primeCount x : ℝ)) =O[atTop] fun x ↦ x ^ (1 + ε) :=
  P.isBigO_primeCount_rpow (hS (1 + ε) (by linarith))

/-! ### Examples -/

/-- For the system of the ordinary primes, where `N_P(x) = ⌊x⌋₊` and the generalized integers
are the positive integers, convergence of `∑_a norm(a) ^ (-2)` gives `⌊x⌋₊ ≤ S x ^ 2`. -/
example {x : ℝ} (hx : 0 ≤ x)
    (hS : Summable fun a : ℕ →₀ ℕ ↦ ofPrimes.integerNorm a ^ (-(2 : ℝ))) :
    (⌊x⌋₊ : ℝ) ≤ (∑' a : ℕ →₀ ℕ, ofPrimes.integerNorm a ^ (-(2 : ℝ))) * x ^ (2 : ℝ) := by
  rw [← integerCount_ofPrimes]
  exact ofPrimes.integerCount_le_tsum_mul_rpow hS hx

/-- Convergence at an exponent `σ` forces `σ > 0`, so `σ = 0` is excluded for every system. -/
example : ¬Summable fun a : ℕ →₀ ℕ ↦ P.integerNorm a ^ (-(0 : ℝ)) := fun h ↦
  lt_irrefl 0 (P.pos_of_summable_integerNorm_rpow_neg h)

end BeurlingPrimeSystem

end TauCeti
