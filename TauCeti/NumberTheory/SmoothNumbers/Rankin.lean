/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.SmoothNumbers.Count
import TauCeti.Analysis.Normed.Group.SummableNormInvRpow
import TauCeti.NumberTheory.SmoothNumbers.Basic

/-!
# Rankin's upper bound for the number of smooth integers

Rankin's trick bounds the number `Ψ(x, y)` of `y`-smooth positive integers up to `x` by a finite
Euler product: for every real `x ≥ 0` and every `σ > 0`,

  `Ψ(x, y) ≤ x ^ σ * ∏_{p ≤ y} (1 - p ^ (-σ))⁻¹`.

The exponent `σ` is a free parameter, and the bound is valid for every `σ > 0`, with no condition
`σ > 1`, because only the finitely many primes `p ≤ y` occur (the Euler product is
`TauCeti.hasSum_rpow_neg_smoothNumbers`).

For `0 ≤ x < 1` the count `Ψ(x, y)` is zero and the bound says nothing. For `x > 1`, decreasing `σ`
makes `x ^ σ` smaller and every factor of the product larger, so to use the bound one chooses `σ`
to balance the two. At `σ = 1` the right side is `x ∏_{p ≤ y} (1 - 1 / p)⁻¹ ≥ x`, which is no
better than `Ψ(x, y) ≤ x`; for `x > 1` the bound only helps for `σ < 1`. For `y > 1` and
`σ = 1 - c / log y` with a constant `0 < c < log y`, so that `0 < σ < 1`, one has
`p ^ (-σ) ≤ e ^ c / p` for all primes `p ≤ y`; if moreover `c < log 2`, then `e ^ c / p < 1` for
every prime and each factor of the product is at most `(1 - e ^ c / p)⁻¹`, while
`x ^ σ = x * exp (-c log x / log y)` for `x > 1` gains a factor exponentially small in
`log x / log y`.

## Main results

* `Nat.smoothNumbersUpTo_card_le_rpow_mul_prod`: Rankin's bound for `Nat.smoothNumbersUpTo N k`,
  at natural cutoffs.
* `TauCeti.smoothCount_le_rpow_mul_prod`: Rankin's bound for `Ψ(x, y)`, at real cutoffs.

## References

* A. Hildebrand, G. Tenenbaum, *Integers without large prime factors*, J. Théor. Nombres
  Bordeaux 5 (1993), 411–484, equation (1.3).
-/

public section

open Finset

/-- **Rankin's bound at natural cutoffs.** For `σ > 0`, the number of positive integers up to `N`
all of whose prime factors are less than `k` is at most `N ^ σ * ∏_{p < k} (1 - p ^ (-σ))⁻¹`. -/
theorem Nat.smoothNumbersUpTo_card_le_rpow_mul_prod (N k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (#(Nat.smoothNumbersUpTo N k) : ℝ) ≤
      (N : ℝ) ^ σ * ∏ p ∈ k.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have hmem : ∀ n ∈ Nat.smoothNumbersUpTo N k, n ∈ k.smoothNumbers :=
    fun n hn ↦ (Nat.mem_smoothNumbersUpTo.1 hn).2
  have hfun : (fun n : k.smoothNumbers ↦ ‖((n : ℕ) : ℝ)‖⁻¹ ^ σ) =
      fun n : k.smoothNumbers ↦ ((n : ℕ) : ℝ) ^ (-σ) := funext fun n ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_neg_eq_inv_rpow]
  have hsum := TauCeti.hasSum_rpow_neg_smoothNumbers hσ k
  -- Count the smooth numbers up to `N` inside the convergent series over all smooth numbers.
  have h := Summable.card_le_rpow_mul_tsum (a := fun n : k.smoothNumbers ↦ ((n : ℕ) : ℝ))
    (τ := σ) (by rw [hfun]; exact hsum.summable) hσ.le N.cast_nonneg
    (s := (Nat.smoothNumbersUpTo N k).subtype (· ∈ k.smoothNumbers)) fun n hn ↦
      ⟨Nat.cast_ne_zero.2 (Nat.ne_zero_of_mem_smoothNumbers n.property), by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.2 (Nat.mem_smoothNumbersUpTo.1 (mem_subtype.1 hn)).1⟩
  rwa [hfun, hsum.tsum_eq, ← card_map (Function.Embedding.subtype _),
    subtype_map_of_mem hmem] at h

namespace TauCeti

/-- **Rankin's bound.** For `x ≥ 0` and `σ > 0`, the number `Ψ(x, y)` of `y`-smooth positive
integers up to `x` is at most `x ^ σ * ∏_{p ≤ y} (1 - p ^ (-σ))⁻¹`, the product being over the
primes `p < ⌊y⌋₊ + 1`. -/
theorem smoothCount_le_rpow_mul_prod {x σ : ℝ} (hx : 0 ≤ x) (hσ : 0 < σ) (y : ℝ) :
    (smoothCount x y : ℝ) ≤
      x ^ σ * ∏ p ∈ (⌊y⌋₊ + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  rw [smoothCount_def]
  exact (Nat.smoothNumbersUpTo_card_le_rpow_mul_prod ⌊x⌋₊ (⌊y⌋₊ + 1) hσ).trans
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx) hσ.le)
      ((hasSum_rpow_neg_smoothNumbers hσ (⌊y⌋₊ + 1)).nonneg
        fun n : (⌊y⌋₊ + 1).smoothNumbers ↦ Real.rpow_nonneg (Nat.cast_nonneg (n : ℕ)) _))

end TauCeti
