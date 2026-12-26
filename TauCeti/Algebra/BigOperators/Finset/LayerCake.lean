/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.Nat.Choose.Basic

/-!
# Layer-cake counting for families of natural numbers and integers

For a family `k` of natural numbers indexed by a finite set `s`, slice the values at every level
`j` and count the indices above it, `Nⱼ = #{i ∈ s | j < kᵢ}`. Each index is counted once at every
level below its value, so `∑ⱼ Nⱼ = ∑ᵢ kᵢ`, and each pair of indices is counted together at every
level below both values, so `∑ⱼ Nⱼ² = ∑_{i, i'} min kᵢ k_{i'}`. For a family of integers the
same count above a common lower bound gives the sum of the distances to this bound.

Combining the two gives the exponent identity behind the Conway–Sloane form of the local density
of a diagonal Jordan form `diag(uᵢ pᵏⁱ)` at an odd prime: the exponent
`∑ⱼ binom(Nⱼ + 1, 2)` of the density, doubled, plus the exponent `∑_{i, i'} (k_{i'} - kᵢ)⁺` of the
cross terms of the `p`-mass, is `(n + 1) ∑ kᵢ`.

## Main results

* `Finset.sum_range_card_filter_lt`: `∑_{j < K} #{i ∈ s | j < kᵢ} = ∑_{i ∈ s} kᵢ` when every `kᵢ`
  is at most `K`.
* `Finset.sum_Ioc_card_filter_le`: `∑_{a < j ≤ b} #{i ∈ s | j ≤ wᵢ} = ∑_{i ∈ s} (wᵢ - a)` for
  integers `wᵢ` in `[a, b]`; `Finset.sum_Ioc_sum_filter_le` is the version with a weight `dᵢ` for
  each index.
* `Finset.sum_sum_min_eq_sum_card_filter_mul_card_filter` counts pairs from two families at
  each level up to any bound on their pairwise minima.
* `Finset.sum_sum_min_eq_sum_sq_card_filter` specializes this count to a single family,
  giving `∑_{i, i' ∈ s} min kᵢ k_{i'} = ∑_{j < K} #{i ∈ s | j < kᵢ}²`.
* `Finset.two_mul_sum_range_choose_add_sum_sum_tsub`:
  `2 ∑_{j < max k} binom(Nⱼ + 1, 2) + ∑_{i, i'} (k_{i'} - kᵢ) = (#s + 1) ∑ kᵢ`.
-/

public section

namespace Finset

variable {ι κ : Type*} (s : Finset ι) (k : ι → ℕ)

/-- **Layer-cake counting.** If every `kᵢ` with `i ∈ s` is at most `K`, then counting at each level
`j < K` the indices with `j < kᵢ` gives `∑_{i ∈ s} kᵢ`. -/
theorem sum_range_card_filter_lt {K : ℕ} (hK : ∀ i ∈ s, k i ≤ K) :
    ∑ j ∈ range K, #{i ∈ s | j < k i} = ∑ i ∈ s, k i := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_filter, show {j ∈ range K | j < k i} = range (k i) by
    ext j; simp only [mem_filter, mem_range]; have := hK i hi; omega, card_range]

/-- **Layer-cake summation for integers.** If every `wᵢ` with `i ∈ s` lies in `[a, b]`, then
summing at each level `j` with `a < j ≤ b` the terms `dᵢ` with `j ≤ wᵢ` gives
`∑_{i ∈ s} (wᵢ - a) dᵢ`. -/
theorem sum_Ioc_sum_filter_le {M : Type*} [AddCommGroup M] (d : ι → M) {w : ι → ℤ} {a b : ℤ}
    (ha : ∀ i ∈ s, a ≤ w i) (hb : ∀ i ∈ s, w i ≤ b) :
    ∑ j ∈ Ioc a b, ∑ i ∈ s with j ≤ w i, d i = ∑ i ∈ s, (w i - a) • d i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have h := sum_Ioc_ite_le_eq_sub (R := ℤ) (ha i hi) (hb i hi)
  rw [Int.cast_id, Int.cast_id] at h
  simp_rw [← h, Finset.sum_smul, ite_smul, one_smul, zero_smul]

/-- **Layer-cake counting for integers.** If every `wᵢ` with `i ∈ s` lies in `[a, b]`, then
counting at each level `j` with `a < j ≤ b` the indices with `j ≤ wᵢ` gives `∑_{i ∈ s} (wᵢ - a)`. -/
theorem sum_Ioc_card_filter_le {w : ι → ℤ} {a b : ℤ} (ha : ∀ i ∈ s, a ≤ w i)
    (hb : ∀ i ∈ s, w i ≤ b) :
    ∑ j ∈ Ioc a b, (#{i ∈ s | j ≤ w i} : ℤ) = ∑ i ∈ s, (w i - a) := by
  simpa using s.sum_Ioc_sum_filter_le (fun _ => (1 : ℤ)) ha hb

/-- **Layer-cake counting for two families.** The sum of pairwise minima of two families of
natural numbers is the sum over levels of the products of their counts above that level.
Only the pairwise minima need to be bounded by `K`. -/
theorem sum_sum_min_eq_sum_card_filter_mul_card_filter (t : Finset κ) (l : κ → ℕ) {K : ℕ}
    (hK : ∀ i ∈ s, ∀ j ∈ t, min (k i) (l j) ≤ K) :
    (∑ i ∈ s, ∑ j ∈ t, min (k i) (l j)) =
      ∑ a ∈ range K, #{i ∈ s | a < k i} * #{j ∈ t | a < l j} := by
  have h (x : ι × κ) (hx : x ∈ s ×ˢ t) : min (k x.1) (l x.2) ≤ K :=
    hK _ (mem_product.mp hx).1 _ (mem_product.mp hx).2
  rw [← sum_product', ← sum_range_card_filter_lt (s ×ˢ t) (fun x => min (k x.1) (l x.2)) h]
  refine sum_congr rfl fun a _ => ?_
  simp only [lt_min_iff, filter_product (fun i => a < k i) (fun j => a < l j), card_product]

/-- **Layer-cake counting for pairs.** If every `kᵢ` with `i ∈ s` is at most `K`, the sum of
pairwise minima equals the sum over levels `j < K` of the squared counts above `j`. -/
theorem sum_sum_min_eq_sum_sq_card_filter (K : ℕ) (hK : ∀ i ∈ s, k i ≤ K) :
    (∑ i ∈ s, ∑ j ∈ s, min (k i) (k j)) = ∑ a ∈ range K, #{i ∈ s | a < k i} ^ 2 := by
  simpa only [sq] using sum_sum_min_eq_sum_card_filter_mul_card_filter s k s k (K := K)
    fun i hi _ _ => (min_le_left _ _).trans (hK i hi)

/-- **The Conway–Sloane exponent identity.** Twice `∑_{j < max k} binom(Nⱼ + 1, 2)`, where
`Nⱼ = #{i ∈ s | j < kᵢ}`, plus `∑_{i, i' ∈ s} (k_{i'} - kᵢ)` (truncated subtraction) is
`(#s + 1) ∑_{i ∈ s} kᵢ`. The first sum is the exponent of `p` in the local density of the
diagonal Jordan form `diag(uᵢ pᵏⁱ)` at an odd prime, the second is the exponent of `√p` in the
cross terms of its Conway–Sloane `p`-mass. -/
theorem two_mul_sum_range_choose_add_sum_sum_tsub :
    2 * ∑ j ∈ range (s.sup k), (#{i ∈ s | j < k i} + 1).choose 2 +
        ∑ i ∈ s, ∑ i' ∈ s, (k i' - k i) =
      (#s + 1) * ∑ i ∈ s, k i := by
  have hK (i : ι) (hi : i ∈ s) : k i ≤ s.sup k := le_sup hi
  have hchoose (N : ℕ) : 2 * (N + 1).choose 2 = N ^ 2 + N := by
    rw [Nat.succ_choose_two, Nat.sq_eq_add_two_mul_choose_two]
    ring
  calc 2 * ∑ j ∈ range (s.sup k), (#{i ∈ s | j < k i} + 1).choose 2 +
        ∑ i ∈ s, ∑ i' ∈ s, (k i' - k i)
      = ∑ i ∈ s, ∑ i' ∈ s, (min (k i) (k i') + (k i' - k i)) + ∑ i ∈ s, k i := by
        simp_rw [mul_sum, hchoose, sum_add_distrib, sum_range_card_filter_lt s k hK,
          ← sum_sum_min_eq_sum_sq_card_filter s k _ hK]
        ring
    _ = (#s + 1) * ∑ i ∈ s, k i := by
        rw [sum_comm]
        simp_rw [show ∀ i i', min (k i) (k i') + (k i' - k i) = k i' from fun i i' => by omega]
        simp [sum_const, add_mul, mul_sum, sum_add_distrib]

end Finset
