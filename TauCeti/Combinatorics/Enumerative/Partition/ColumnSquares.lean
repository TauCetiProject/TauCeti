/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import Mathlib.Data.Fintype.Fin
import TauCeti.Algebra.BigOperators.Finset.LayerCake
import TauCeti.Combinatorics.Enumerative.Partition.TwoRow

/-!
# Powers of column lengths of partitions

Applying `Nat.Partition.sum_sq_parts_eq_add_two_mul_sum_choose_two` to the conjugate `μ'` of a
partition `μ` of `n` expresses `∑ⱼ (μ'ⱼ)²` as `n` plus twice the number of unordered pairs of
distinct cells in a common column. The first `m` columns contain all such pairs exactly when
at most one part exceeds `m`
(`Nat.Partition.sum_sq_conjugate_parts_eq_add_two_mul_sum_choose_two_iff`).
Counting the cells of a common column by pairs of rows instead gives
`∑ⱼ (μ'ⱼ)² = ∑_{i, i'} min μᵢ μ_{i'}`, a sum over ordered pairs of parts
(`Nat.Partition.sum_map_sum_map_min_eq_sum_sq_conjugate_parts`).

The power sums of the parts in `TauCeti.Combinatorics.Enumerative.Partition.Basic` give the
following results for column lengths.

* For `k ≠ 1`, `∑ⱼ (μ'ⱼ)ᵏ = n` holds exactly for the one-row partition `(n)`
  (`Nat.Partition.sum_pow_conjugate_parts_eq_self_iff`).
* For `k ≠ 0`, away from `(n)` we have `n + 2ᵏ ≤ ∑ⱼ (μ'ⱼ)ᵏ + 2`
  (`Nat.Partition.add_two_pow_le_sum_pow_conjugate_parts_add_two`).
* For `k ≠ 1`, `∑ⱼ (μ'ⱼ)ᵏ + 2 = n + 2ᵏ` holds exactly for `(n - 1, 1)`
  (`Nat.Partition.sum_pow_conjugate_parts_add_two_eq_iff`).

At `k = 2`, the column sum `∑ⱼ (μ'ⱼ)²` is the dimension of the centralizer of a nilpotent
endomorphism of Jordan type `μ`. The regular type `(n)` gives the minimum dimension `n`.
For `n ≥ 2`, the next dimension is `n + 2`, attained exactly at the subregular type `(n - 1, 1)`.
For `n = 0` or `n = 1` there is only one partition and no subregular type.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*,
  §6.1: centralizer dimensions in terms of the conjugate partition.
-/

public section

namespace Nat.Partition

open Finset

variable {n : ℕ} (μ : n.Partition)

/-- **Column squares and pairs of cells.** The excess of the sum of squared column lengths over
`n` is twice the number of pairs of cells in a common column. Counting only the first `m` columns
gives the full count exactly when at most one row extends beyond them. -/
theorem sum_sq_conjugate_parts_eq_add_two_mul_sum_choose_two_iff (m : ℕ) :
    (μ.conjugate.parts.map (· ^ 2)).sum =
        n + 2 * ∑ k ∈ range m, (μ.parts.filter (k < ·)).card.choose 2 ↔
      (μ.parts.filter (m < ·)).card ≤ 1 := by
  -- Count through a bound on all parts, then isolate the omitted columns.
  have hbound : ∀ i ∈ μ.parts, i ≤ m + (n + 1) :=
    fun _ hi => (le_of_mem_parts hi).trans (by omega)
  have htail (a b : ℕ) : n + 2 * (a + b) = n + 2 * a ↔ b = 0 := by omega
  rw [sum_sq_parts_eq_add_two_mul_sum_choose_two,
    μ.sum_map_conjugate_parts (·.choose 2) rfl hbound, sum_range_add]
  rw [htail, sum_eq_zero_iff]
  constructor
  · intro h
    have hzero := h 0 (mem_range.mpr (Nat.succ_pos n))
    rw [Nat.add_zero, Nat.choose_eq_zero_iff] at hzero
    exact Nat.le_of_lt_succ hzero
  · intro h k _
    apply Nat.choose_eq_zero_of_lt
    exact Nat.lt_succ_of_le ((Multiset.card_le_card
      (μ.parts.monotone_filter_right fun _ hi => lt_of_le_of_lt (Nat.le_add_right m k) hi)).trans h)

/-- **Column squares as a sum of pairwise minima.** The sum of the squared column lengths of a
partition `μ` is `∑_{i, i'} min μᵢ μ_{i'}`, summed over ordered pairs of parts: both sides count
the triples of a column and two cells in it, one in row `i` and one in row `i'`. -/
theorem sum_map_sum_map_min_eq_sum_sq_conjugate_parts :
    (μ.parts.map fun i ↦ (μ.parts.map (min i)).sum).sum =
      (μ.conjugate.parts.map (· ^ 2)).sum := by
  have hbound : ∀ i ∈ μ.parts, i ≤ n := fun _ hi ↦ μ.le_of_mem_parts hi
  rw [μ.sum_map_conjugate_parts (· ^ 2) (by simp) hbound]
  -- Index the parts by the positions of a list, and count by layers.
  obtain ⟨l, hl⟩ : ∃ l : List ℕ, μ.parts = l := ⟨_, (Multiset.coe_toList _).symm⟩
  rw [hl] at hbound ⊢
  simp only [Multiset.map_coe, Multiset.sum_coe, Multiset.filter_coe, Multiset.coe_card,
    ← List.countP_eq_length_filter]
  rw [← Fin.sum_univ_fun_getElem]
  simp only [← Fin.sum_univ_fun_getElem l (min _)]
  rw [sum_sum_min_eq_sum_sq_card_filter univ (fun i : Fin l.length ↦ l[(i : ℕ)]) n
    fun i _ ↦ hbound _ (Multiset.mem_coe.2 (List.getElem_mem _))]
  refine sum_congr rfl fun a _ ↦ ?_
  have h := List.countP_ofFn (fun i : Fin l.length ↦ l[(i : ℕ)]) (fun b ↦ decide (a < b))
  rw [List.ofFn_getElem] at h
  simp only [h, decide_eq_true_eq]

/-- **The regular Jordan type.** For every exponent `k ≠ 1`, the sum of the `k`-th powers of the
parts of the conjugate partition equals `n` exactly for the one-row partition `(n)`. -/
theorem sum_pow_conjugate_parts_eq_self_iff {k : ℕ} (hk : k ≠ 1) :
    (μ.conjugate.parts.map (· ^ k)).sum = n ↔ μ = indiscrete n := by
  rw [sum_pow_parts_eq_self_iff _ hk, Function.Involutive.eq_iff conjugate_conjugate,
    TauCeti.Nat.Partition.conjugate_ones]

/-- **The gap above the regular Jordan type.** Away from the one-row partition, for every positive
exponent `k`, the sum of the `k`-th powers of the parts of the conjugate partition satisfies
`n + 2 ^ k ≤ ∑ⱼ (μ'ⱼ)ᵏ + 2`. -/
theorem add_two_pow_le_sum_pow_conjugate_parts_add_two {k : ℕ} (hk : k ≠ 0)
    (h : μ ≠ indiscrete n) :
    n + 2 ^ k ≤ (μ.conjugate.parts.map (· ^ k)).sum + 2 :=
  add_two_pow_le_sum_pow_parts_add_two μ.conjugate hk fun hc =>
    h (by rw [← conjugate_conjugate μ, hc, TauCeti.Nat.Partition.conjugate_ones])

/-- **The subregular Jordan type.** For every exponent `k ≠ 1`, the sum of the `k`-th powers of
the parts of the conjugate partition satisfies `∑ⱼ (μ'ⱼ)ᵏ + 2 = n + 2 ^ k` exactly for the
partition `(n - 1, 1)`. Both sides are false for `n < 2`. -/
theorem sum_pow_conjugate_parts_add_two_eq_iff {k : ℕ} (hk : k ≠ 1) :
    (μ.conjugate.parts.map (· ^ k)).sum + 2 = n + 2 ^ k ↔ μ.parts = {n - 1, 1} := by
  rw [sum_pow_parts_add_two_eq_iff _ hk, conjugate_parts_eq_cons_two_replicate_one_iff]

end Nat.Partition
