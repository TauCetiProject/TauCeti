/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Partitions with large parts, counted by their largest part

Fix `u ≥ 0`. The partitions of `m` all of whose parts exceed `u` are counted by the partitions
`ν` of the numbers `i` with `i + u j = m`, where `j` is the largest part of `ν`:

`#{μ ⊢ m : every part of μ is larger than u}`
`  = ∑_{i + u j = m} #{ν ⊢ i : the largest part of ν is j}`.

Lowering every part of `μ` by `u` gives a partition of `m - u j` into `j` parts, where `j` is the
number of parts of `μ`, and conjugation exchanges the number of parts with the largest part.
Equivalently, as formal power series,

`∏_{j ≥ u + 1} (1 - X ^ j)⁻¹ = ∑_{n ≥ 0} f_n(X) X ^ (u n)`, where
`f_n(X) = ∑_N #{ν ⊢ N : the largest part of ν is n} X ^ N`.

By Hall's identity, the value of `f_n` at `p⁻¹` is the sum `∑_{λ ⊢ n} 1 / |Aut A_λ|` over the
finite abelian `p`-groups `A_λ` of order `p ^ n`; the identity then turns the weighted sum
`∑_A 1 / (|A| ^ u |Aut A|)` over all finite abelian `p`-groups into the product
`∏_{j ≥ u + 1} (1 - p ^ (-j))⁻¹` of the Cohen–Lenstra mass formula.

The largest part of a partition is `ν.parts.sup`, which is `0` for the empty partition of `0`.

## Main results

* `Nat.Partition.card_filter_card_parts_eq_card_filter_sup_eq`: conjugation shows that as many
  partitions of `n` have `j` parts as have largest part `j`.
* `Nat.Partition.card_filter_forall_lt_card_parts_eq`: lowering every part by `u` identifies the
  partitions of `n + u j` into `j` parts larger than `u` with the partitions of `n` into `j` parts.
* `Nat.Partition.card_restricted_lt_eq_sum_card_filter_sup_eq`: the count of partitions of `m`
  with every part larger than `u`, as a sum over the largest part.
* `Nat.Partition.hasSum_mk_card_filter_sup_eq_mul_X_pow` and
  `Nat.Partition.tprod_eq_tsum_mk_card_filter_sup_eq_mul_X_pow`: the generating-function form.

## References

* P. Majumder, *An elementary proof of a power series identity for the weighted sum of all finite
  abelian p-groups*, arXiv:1407.3066, Lemmas 1–2.
-/

public section

open Finset PowerSeries

namespace Nat.Partition

/-- No partition of `n` has a largest part greater than `n`. -/
theorem card_filter_sup_eq_eq_zero {n j : ℕ} (h : n < j) :
    #{ν : n.Partition | ν.parts.sup = j} = 0 := by
  rw [Finset.card_eq_zero, filter_eq_empty_iff]
  intro ν _ hν
  have : ν.parts.sup ≤ n := Multiset.sup_le.2 fun _ hi ↦ ν.le_of_mem_parts hi
  omega

/-- **Conjugation exchanges the number of parts with the largest part**: as many partitions of `n`
have exactly `j` parts as have largest part `j`. -/
theorem card_filter_card_parts_eq_card_filter_sup_eq (n j : ℕ) :
    #{ν : n.Partition | Multiset.card ν.parts = j} = #{ν : n.Partition | ν.parts.sup = j} := by
  refine card_nbij' conjugate conjugate (fun ν hν ↦ ?_) (fun ν hν ↦ ?_)
    (fun ν _ ↦ conjugate_conjugate ν) (fun ν _ ↦ conjugate_conjugate ν)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hν ⊢
    rw [sup_conjugate_parts, hν]
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hν ⊢
    rw [card_conjugate_parts, hν]

/-- **Lowering every part by `u`** identifies the partitions of `n + u j` into `j` parts, all larger
than `u`, with the partitions of `n` into `j` parts. -/
theorem card_filter_forall_lt_card_parts_eq (u n j : ℕ) :
    #{μ : (n + u * j).Partition | (∀ a ∈ μ.parts, u < a) ∧ Multiset.card μ.parts = j} =
      #{ν : n.Partition | Multiset.card ν.parts = j} := by
  have sum_map_add (s : Multiset ℕ) : (s.map (· + u)).sum = s.sum + u * Multiset.card s := by
    rw [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
      smul_eq_mul, Nat.mul_comm]
  -- Every part of `μ` exceeds `u`, so lowering the parts by `u` is undone by raising them.
  have map_add_map_sub {s : Multiset ℕ} (hs : ∀ a ∈ s, u < a) :
      (s.map (· - u)).map (· + u) = s := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun a ha ↦ ?_).trans (Multiset.map_id' _)
    have := hs a ha
    simp only [Function.comp_apply]
    omega
  refine card_bij'
    (fun μ hμ ↦ ⟨μ.parts.map (· - u), fun hi ↦ ?pos, ?sum⟩)
    (fun ν hν ↦ ⟨ν.parts.map (· + u), fun hi ↦ ?pos', ?sum'⟩) ?mem ?mem' ?inv ?inv'
  case pos =>
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
    have := (mem_filter.1 hμ).2.1 a ha
    omega
  case pos' =>
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
    have := ν.parts_pos ha
    omega
  case sum =>
    have h := congrArg Multiset.sum (map_add_map_sub (mem_filter.1 hμ).2.1)
    rw [sum_map_add, Multiset.card_map, (mem_filter.1 hμ).2.2, μ.parts_sum] at h
    omega
  case sum' => rw [sum_map_add, ν.parts_sum, (mem_filter.1 hν).2]
  case mem => exact fun μ hμ ↦ mem_filter.2 ⟨mem_univ _, by simpa using (mem_filter.1 hμ).2.2⟩
  case mem' =>
    intro ν hν
    refine mem_filter.2 ⟨mem_univ _, fun a ha ↦ ?_, by simpa using (mem_filter.1 hν).2⟩
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    have := ν.parts_pos hb
    omega
  case inv => exact fun μ hμ ↦ Nat.Partition.ext (map_add_map_sub (mem_filter.1 hμ).2.1)
  case inv' =>
    intro ν _
    ext1
    simp [Multiset.map_map]

/-- The parts of a partition into `j` parts, all larger than `u`, sum to at least `(u + 1) j`, so
no partition of `m < (u + 1) j` has this shape. -/
theorem card_filter_forall_lt_card_parts_eq_eq_zero {u m j : ℕ} (h : m < (u + 1) * j) :
    #{μ : m.Partition | (∀ a ∈ μ.parts, u < a) ∧ Multiset.card μ.parts = j} = 0 := by
  rw [Finset.card_eq_zero, filter_eq_empty_iff]
  rintro μ - ⟨hu, rfl⟩
  have := Multiset.card_nsmul_le_sum (s := μ.parts) (a := u + 1) hu
  rw [μ.parts_sum, smul_eq_mul, Nat.mul_comm] at this
  exact lt_irrefl _ (h.trans_le this)

/-- **Partitions with large parts by largest part.** The partitions of `m` with every part larger
than `u` are counted by the partitions of `m - u j` with largest part `j`, summed over `j`. In the
sum only the pairs `(m - u j, j)` with `u j ≤ m` contribute: for `u j > m` the index `j` is
positive, and no partition of `0` has a positive largest part. -/
theorem card_restricted_lt_eq_sum_card_filter_sup_eq (u m : ℕ) :
    #(restricted m (u < ·)) =
      ∑ j ∈ range (m + 1), #{ν : (m - u * j).Partition | ν.parts.sup = j} := by
  rw [card_eq_sum_card_fiberwise (f := fun μ ↦ Multiset.card μ.parts) (t := range (m + 1))
    fun μ _ ↦ mem_range.2 (Nat.lt_succ_of_le μ.card_parts_le)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [restricted, filter_filter]
  rcases le_or_gt (u * j) m with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [card_filter_forall_lt_card_parts_eq, Nat.add_sub_cancel,
      card_filter_card_parts_eq_card_filter_sup_eq]
  · have hj : 0 < j := Nat.pos_of_ne_zero fun hj ↦ by simp [hj] at h
    rw [card_filter_forall_lt_card_parts_eq_eq_zero (h.trans_le (by gcongr; omega)),
      Nat.sub_eq_zero_of_le h.le,
      card_filter_sup_eq_eq_zero hj]

open PowerSeries.WithPiTopology

variable (R : Type*) [TopologicalSpace R]

/-- **Generating function of partitions with large parts by largest part.** The generating
function of the partitions with every part larger than `u` is
`∑_{n ≥ 0} f_n(X) X ^ (u n)`, where `f_n(X) = ∑_N #{ν ⊢ N : the largest part of ν is n} X ^ N`. -/
theorem hasSum_mk_card_filter_sup_eq_mul_X_pow [Semiring R] (u : ℕ) :
    HasSum
      (fun n ↦ PowerSeries.mk (fun N ↦ (#{ν : N.Partition | ν.parts.sup = n} : R)) * X ^ (u * n))
      (PowerSeries.mk fun m ↦ (#(restricted m (u < ·)) : R)) := by
  rw [hasSum_iff_hasSum_coeff]
  intro d
  simp only [coeff_mul_X_pow', coeff_mk, card_restricted_lt_eq_sum_card_filter_sup_eq,
    Nat.cast_sum]
  -- Only `n ≤ d` contribute, and for these the truncated index `d - u n` is harmless.
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := range (d + 1))
    fun n hn ↦ ?_ using 1
  · refine sum_congr rfl fun n _ ↦ ?_
    split_ifs with h
    · rfl
    · have hn : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by simp [hn] at h
      rw [Nat.sub_eq_zero_of_le (not_le.1 h).le, card_filter_sup_eq_eq_zero hn, Nat.cast_zero]
  · rw [mem_range, not_lt] at hn
    split_ifs
    · rw [card_filter_sup_eq_eq_zero (by omega), Nat.cast_zero]
    · rfl

/-- **Partitions with large parts by largest part**, as an identity of formal power series:
`∏_{j ≥ u + 1} (1 - X ^ j)⁻¹ = ∑_{n ≥ 0} f_n(X) X ^ (u n)`, with
`f_n(X) = ∑_N #{ν ⊢ N : the largest part of ν is n} X ^ N`. The inverse `(1 - X ^ j)⁻¹` is
written as the geometric series `∑_k X ^ (j k)`, as in
`Nat.Partition.powerSeriesMk_card_restricted_eq_tprod`. -/
theorem tprod_eq_tsum_mk_card_filter_sup_eq_mul_X_pow [CommSemiring R] [T2Space R]
    [IsTopologicalSemiring R] (u : ℕ) :
    ∏' i, (if u < i + 1 then ∑' k, (X : R⟦X⟧) ^ ((i + 1) * k) else 1) =
      ∑' n, PowerSeries.mk (fun N ↦ (#{ν : N.Partition | ν.parts.sup = n} : R)) *
        X ^ (u * n) := by
  rw [← powerSeriesMk_card_restricted_eq_tprod,
    (hasSum_mk_card_filter_sup_eq_mul_X_pow R u).tsum_eq]

end Nat.Partition
