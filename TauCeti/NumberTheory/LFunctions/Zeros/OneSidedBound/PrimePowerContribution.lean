/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ChainPrimeGain
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Uncapped local contributions to a place prime sum

The prime gain is computed with a positive-part kernel along the powers of one prime. If
all place weights are at least `y / (A + 1)` for an order `y ≥ 0`, the kernel itself vanishes
beyond `A`. Thus the cutoff in `placeLocalPrimeSum` is unnecessary, and the uncapped local
sum can be converted back to the finite von Mangoldt contribution at the same prime.

The local normalization is that of `New.Data.localPrimeSum` in
`grh/src/New/UpperBound/Size/ShortColumns.lean` of lsernau/grh-lean (`72fead1`).
-/

public section

open Finset

namespace TauCeti.OneSidedBound

variable {ι : Type*} {d : ℕ} [Fact d.Prime] {A : ℕ} {y : ℝ} {κ : ι → ℝ}
  {next : ℕ → ι → ι} {σ : ι} {p : ℕ}

private theorem kernel_eq_zero_of_cutoff (hy : 0 ≤ y)
    (hκ : ∀ τ, y / ((A : ℝ) + 1) ≤ κ τ) {n : ℕ} (hn : A < n) :
    max (y / (n : ℝ) - κ (next n σ)) 0 = 0 := by
  have hAn : (A : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  exact max_eq_right (sub_nonpos.mpr
    ((div_le_div_of_nonneg_left hy (by positivity) hAn).trans (hκ _)))

/-- When the weights dominate `y / (A + 1)`, the local sum of positive parts is unchanged by
imposing a cutoff at `A`. This does not require `A` itself to be positive. -/
theorem placeLocalPrimeSum_eq_localPrimeSum (hy : 0 ≤ y)
    (hκ : ∀ τ, y / ((A : ℝ) + 1) ≤ κ τ) :
    placeLocalPrimeSum d A κ next y σ p =
      localPrimeSum d p (fun n ↦ max (y / n - κ (next n σ)) 0) := by
  rw [placeLocalPrimeSum_def, localPrimeSum_def, localPrimeSum_def]
  congr 1
  refine tsum_congr fun e ↦ ?_
  by_cases he : p ^ e ≤ A
  · simp only [he, ite_true]
  · simp only [he, ite_false, kernel_eq_zero_of_cutoff hy hκ (lt_of_not_ge he)]

/-- The uncapped local sum, multiplied by `2 log p`, equals the contribution of the powers
of `p` up to `A` to the Legendre-weighted prime sum at the place `σ`. -/
theorem two_mul_log_mul_localPrimeSum_max_eq_sum_primeWeight (hp : p.Prime) (hy : 0 ≤ y)
    (hκ : ∀ τ, y / ((A : ℝ) + 1) ≤ κ τ) :
    (2 * Real.log p) * localPrimeSum d p (fun n ↦ max (y / n - κ (next n σ)) 0) =
      ∑ e ∈ Icc 1 (Nat.log p A), primeWeight d 1 (p ^ e) *
        max (y / (p ^ e : ℕ) - κ (next (p ^ e) σ)) 0 := by
  rw [two_mul_log_mul_localPrimeSum_eq_sum_primePower hp
    (fun _ _ hn ↦ kernel_eq_zero_of_cutoff hy hκ hn)]
  simp only [primeWeight_one]

end TauCeti.OneSidedBound
