/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Ring.QPochhammer.Basic

import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Enumerative.Partition.LargestPart
import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.Staircase

/-!
# Partitions by number of parts, Euler's recurrence, and distinct-parts staircase

This file develops the enumeration of integer partitions by number of parts (`TauCeti.partsCount`),
Euler's pentagonal recurrence for the partition function `p(n)`, and Stanley's staircase bijection
for partitions into distinct parts:

* **Partitions into `k` parts** (`TauCeti.partsCount`): boundary values, total sum
  `∑ k ∈ range (n + 1), p_k(n) = p(n)`, the bijective recurrence
  `p_{k + 1}(n + 1) = p_k(n) + p_{k + 1}(n - k)` (`TauCeti.partsCount_succ_succ`), and the
  generating-function identity `(∑_n p_k(n) X^n) * (X; X)_k = X^k` over every commutative ring
  (`TauCeti.partsCount_series_mul_qPochhammer`), deduced from conjugation and the largest-part
  generating function.
* **Euler's pentagonal recurrence** (`TauCeti.card_partition_eq_sum_pentagonal`): for every
  `n ≥ 1`, in `ℤ`,
  `p(n) = ∑ k ∈ Icc 1 n, (-1) ^ (k + 1) * (p(n - k(3k - 1)/2) + p(n - k(3k + 1)/2))`
  (with out-of-range terms taken as `0`), deduced from
  `Nat.Partition.partCountGenFun (1 : ℤ) * PowerSeries.pentagonalSeries ℤ = 1`.
* **Staircase bijection for distinct parts** (`TauCeti.card_distincts_card_eq`): partitions of
  `m + k (k + 1) / 2` into `k` distinct parts are equinumerous with partitions of `m` into at most
  `k` parts, proved by composing `Nat.Partition.removeFirstColumnEquiv` with
  `YoungDiagram.addStaircase`.

## Main definitions

* `TauCeti.partsCount n k`: the number of partitions of `n` with exactly `k` parts.

## Main results

* `TauCeti.partsCount_zero_right`, `TauCeti.partsCount_zero_left`, `TauCeti.partsCount_one_right`,
  `TauCeti.partsCount_self`, `TauCeti.partsCount_eq_zero_of_lt`, `TauCeti.sum_partsCount`:
  boundary values and total sum.
* `TauCeti.partsCount_succ_succ`: `p_{k + 1}(n + 1) = p_k(n) + p_{k + 1}(n - k)`.
* `TauCeti.partsCount_series_mul_qPochhammer`:
  `PowerSeries.mk (fun n ↦ (partsCount n k : R)) * qPochhammer X X k = X ^ k`.
* `TauCeti.card_partition_eq_sum_pentagonal`: Euler's pentagonal recurrence for `p(n)`.
* `TauCeti.card_distincts_card_eq`: Stanley's Proposition 1.8.6(c),
  `#{μ ∈ Nat.Partition.distincts (m + k * (k + 1) / 2) | μ.parts.card = k} =
    #{ν : m.Partition | ν.parts.card ≤ k}`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge University Press,
  2012, Section 1.7, pp. 65–66, and Section 1.8, (1.76), (1.91), and Proposition 1.8.6(c),
  pp. 68–77.
-/

public section

open Finset PowerSeries

namespace TauCeti

/-! ### Partitions into `k` parts -/

/-- `p_k(n)`, the number of partitions of `n` into exactly `k` parts. -/
def partsCount (n k : ℕ) : ℕ :=
  #{μ : n.Partition | μ.parts.card = k}

/-- Only the empty partition of `0` has `0` parts. -/
@[simp]
theorem partsCount_zero_right (n : ℕ) : partsCount n 0 = if n = 0 then 1 else 0 := by
  simp only [partsCount, Multiset.card_eq_zero, Nat.Partition.parts_eq_zero_iff]
  split_ifs with hn
  · subst hn; simp
  · simp [hn]

/-- `p_k(0) = 1` if `k = 0` and `0` otherwise. -/
@[simp]
theorem partsCount_zero_left (k : ℕ) : partsCount 0 k = if k = 0 then 1 else 0 := by
  simp only [partsCount, Nat.Partition.partition_zero_parts, Multiset.card_zero, eq_comm (a := 0)]
  split_ifs with hk <;> simp [hk]

/-- If `n < k`, no partition of `n` has `k` parts because every part is positive. -/
theorem partsCount_eq_zero_of_lt {n k : ℕ} (h : n < k) : partsCount n k = 0 :=
  card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun μ _ hcard ↦ by
    have := μ.card_parts_le
    omega

/-- Every nonzero natural number `n` has a unique partition into `1` part, namely `(n)`. -/
@[simp]
theorem partsCount_one_right {n : ℕ} (hn : n ≠ 0) : partsCount n 1 = 1 := by
  have h (μ : n.Partition) : μ.parts.card = 1 ↔ μ = Nat.Partition.indiscrete n :=
    ⟨fun hc ↦ μ.card_parts_le_one_iff.mp hc.le,
      fun hμ ↦ by rw [hμ, Nat.Partition.indiscrete_parts hn, Multiset.card_singleton]⟩
  simp [partsCount, h, Finset.filter_eq']

/-- Every `n` has a unique partition into `n` parts, namely `(1, …, 1)`. -/
@[simp]
theorem partsCount_self (n : ℕ) : partsCount n n = 1 := by
  have h (μ : n.Partition) : μ.parts.card = n ↔ μ = TauCeti.Nat.Partition.ones n := by
    simpa using μ.sum_pow_parts_eq_self_iff (k := 0) zero_ne_one
  simp [partsCount, h, Finset.filter_eq']

/-- Summing `p_k(n)` over `k ≤ n` recovers the total partition count `p(n)`. -/
theorem sum_partsCount (n : ℕ) :
    ∑ k ∈ range (n + 1), partsCount n k = Fintype.card n.Partition := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun μ : n.Partition ↦ μ.parts.card)
    fun μ _ ↦ mem_range.mpr (Nat.lt_succ_of_le μ.card_parts_le)]
  rfl

/-- Bijection between partitions of `n + 1` into `k + 1` parts containing `1` and partitions of `n`
into `k` parts, by erasing one part equal to `1`. -/
private theorem card_partsCount_mem_one (n k : ℕ) :
    #((univ.filter fun μ : (n + 1).Partition ↦ μ.parts.card = k + 1).filter
        fun μ ↦ 1 ∈ μ.parts) = partsCount n k := by
  set e := Nat.Partition.partitionWithPartEquiv (n := n + 1) (a := 1) le_rfl (Nat.le_add_left 1 n)
  refine Finset.card_bij' (fun μ hμ ↦ e ⟨μ, (mem_filter.mp hμ).right⟩) (fun ν _ ↦ (e.symm ν).val)
    ?_ ?_ ?_ ?_
  · intro μ hμ
    simp only [mem_filter, mem_univ, true_and] at hμ ⊢
    rw [Nat.Partition.partitionWithPartEquiv_apply_parts, Multiset.card_erase_of_mem hμ.right,
      hμ.left]
    simp
  · intro ν hν
    simp only [mem_filter, mem_univ, true_and] at hν ⊢
    refine ⟨?_, (e.symm ν).property⟩
    rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.card_cons, hν]
  · intro μ _
    simp [e]
  · intro ν _
    simp [e]

/-- Bijection between partitions of `n + 1` into `k + 1` parts with no part `1` and partitions of
`n - k` into `k + 1` parts, by lowering every part by `1`. -/
private theorem card_partsCount_notMem_one (n k : ℕ) :
    #((univ.filter fun μ : (n + 1).Partition ↦ μ.parts.card = k + 1).filter
        fun μ ↦ 1 ∉ μ.parts) = partsCount (n - k) (k + 1) := by
  have hfilter : ((univ.filter fun μ : (n + 1).Partition ↦ μ.parts.card = k + 1).filter
      fun μ ↦ 1 ∉ μ.parts) =
      univ.filter fun μ : (n + 1).Partition ↦ (∀ a ∈ μ.parts, 1 < a) ∧ μ.parts.card = k + 1 := by
    ext μ
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hc, h1⟩ ↦ ⟨fun a ha ↦ ?_, hc⟩,
      fun ⟨hlt, hc⟩ ↦ ⟨hc, fun h1 ↦ lt_irrefl 1 (hlt 1 h1)⟩⟩
    have := μ.parts_pos ha
    have : a ≠ 1 := fun heq ↦ h1 (heq ▸ ha)
    omega
  rw [hfilter]
  rcases le_or_gt k n with hkn | hkn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkn
    have h :=
      Nat.Partition.card_filter_forall_lt_card_parts_eq_card_filter_card_parts_eq 1 m (k + 1)
    rw [one_mul, ← add_assoc] at h
    rw [Nat.add_sub_cancel]
    simpa [partsCount] using h
  · rw [Nat.sub_eq_zero_of_le hkn.le, partsCount_zero_left, ite_eq_right (Nat.succ_ne_zero k)]
    exact Nat.Partition.card_filter_forall_lt_card_parts_eq_eq_zero (u := 1) (by omega)

/-- **Recurrence for partitions by number of parts.** For all `n` and `k`,
`p_{k + 1}(n + 1) = p_k(n) + p_{k + 1}(n - k)` (with natural subtraction). -/
theorem partsCount_succ_succ (n k : ℕ) :
    partsCount (n + 1) (k + 1) = partsCount n k + partsCount (n - k) (k + 1) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun μ : (n + 1).Partition ↦ μ.parts.card = k + 1)
    (p := fun μ : (n + 1).Partition ↦ 1 ∈ μ.parts)
  rw [card_partsCount_mem_one, card_partsCount_notMem_one] at hsplit
  exact hsplit.symm

/-- **Generating series for partitions with exactly `k` parts**:
`(∑_n p_k(n) X^n) * (X; X)_k = X^k` over every commutative ring. -/
theorem partsCount_series_mul_qPochhammer (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (partsCount n k : R)) * qPochhammer (X : R⟦X⟧) X k = X ^ k := by
  simpa only [partsCount, Nat.Partition.card_filter_card_parts_eq_card_filter_sup_eq] using
    Nat.Partition.powerSeriesMk_card_filter_sup_eq_mul_qPochhammer (R := R) k

/-! ### Euler's pentagonal recurrence -/

/-- For every `k : ℤ`, `|k| ≤ pentagonal k`. -/
private theorem natAbs_le_pentagonal (k : ℤ) : k.natAbs ≤ pentagonal k := by
  have h2 := two_mul_natCast_pentagonal k
  rcases Nat.eq_zero_or_pos k.natAbs with _ | _
  · omega
  · have : (k.natAbs : ℤ) ≤ pentagonal k := by
      rcases Int.natAbs_eq k with hk | hk <;> nlinarith
    exact_mod_cast this

/-- Reindexing the degree-`n` coefficient of `pentagonalSeries ℤ * partCountGenFun 1` as a sum over
`k ∈ Icc (-n) n`. -/
private theorem coeff_pentagonal_mul_partCountGenFun_eq_sum_Icc (n : ℕ) :
    coeff n (PowerSeries.pentagonalSeries ℤ * Nat.Partition.partCountGenFun (1 : ℤ)) =
      ∑ k ∈ Icc (-(n : ℤ)) (n : ℤ),
        if pentagonal k ≤ n then
          k.negOnePow * (Fintype.card (Nat.Partition (n - pentagonal k)) : ℤ)
        else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (PowerSeries.pentagonalSeries ℤ) *
      coeff j (Nat.Partition.partCountGenFun (1 : ℤ)))]
  have hterm (m : ℕ) :
      coeff m (PowerSeries.pentagonalSeries ℤ) *
          coeff (n - m) (Nat.Partition.partCountGenFun (1 : ℤ)) =
        Function.extend pentagonal
          (fun k ↦ k.negOnePow * (Fintype.card (Nat.Partition (n - pentagonal k)) : ℤ)) 0 m := by
    simp only [Nat.Partition.coeff_partCountGenFun, one_pow, sum_const, card_univ, nsmul_eq_mul,
      mul_one]
    exact PowerSeries.coeff_pentagonalSeries_mul_eq_extend ℤ m
      (fun r ↦ (Fintype.card (Nat.Partition (n - r)) : ℤ))
  simp_rw [hterm]
  rw [← sum_filter_add_sum_filter_not (Icc (-(n : ℤ)) n) (fun k : ℤ ↦ pentagonal k ≤ n),
    sum_eq_zero (fun k hk ↦ ite_eq_right (mem_filter.mp hk).right), add_zero]
  symm
  refine Finset.sum_of_injOn pentagonal pentagonal_injective.injOn ?_ ?_ ?_
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).right)
  · intro m hm hnot
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨k, rfl⟩
    apply hnot
    have hle : pentagonal k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have habs := natAbs_le_pentagonal k
    refine ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hle⟩, rfl⟩ <;> omega
  · intro k hk
    rw [ite_eq_left (mem_filter.mp hk).right, pentagonal_injective.extend_apply]

/-- **Euler's pentagonal recurrence** (Stanley's (1.91)): for every `n ≥ 1`, in `ℤ`,
`p(n) = ∑ k ∈ Icc 1 n, (-1) ^ (k + 1) * (p(n - k(3k - 1)/2) + p(n - k(3k + 1)/2))`,
with out-of-range terms taken as `0`. -/
theorem card_partition_eq_sum_pentagonal {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (Nat.Partition n) : ℤ) =
      ∑ k ∈ Icc 1 n, (-1 : ℤ) ^ (k + 1) *
        ((if k * (3 * k - 1) / 2 ≤ n then
            (Fintype.card (Nat.Partition (n - k * (3 * k - 1) / 2)) : ℤ) else 0) +
          (if k * (3 * k + 1) / 2 ≤ n then
            (Fintype.card (Nat.Partition (n - k * (3 * k + 1) / 2)) : ℤ) else 0)) := by
  have h0 : coeff n (PowerSeries.pentagonalSeries ℤ *
      Nat.Partition.partCountGenFun (1 : ℤ)) = 0 := by
    rw [mul_comm, Nat.Partition.partCountGenFun_one_mul_pentagonalSeries ℤ,
      PowerSeries.coeff_one, ite_eq_right (by omega)]
  rw [coeff_pentagonal_mul_partCountGenFun_eq_sum_Icc,
    Finset.sum_Icc_neg_natCast_eq_add_sum_range] at h0
  have hp0 : pentagonal (0 : ℤ) = 0 := by simp [pentagonal_def]
  simp only [hp0, Nat.zero_le, ↓reduceIte, Int.negOnePow_zero, Units.val_one, one_mul,
    Nat.sub_zero] at h0
  rw [eq_neg_of_add_eq_zero_left h0, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  set k : ℕ := 1 + j
  have hjk : ((j : ℤ) + 1) = (k : ℤ) := by omega
  have hpk : pentagonal (k : ℤ) = k * (3 * k - 1) / 2 := by
    have h2 := two_mul_natCast_pentagonal (k : ℤ)
    have hsub : (3 * (k : ℤ) - 1) = ((3 * k - 1 : ℕ) : ℤ) := by omega
    have hnat : 2 * pentagonal (k : ℤ) = k * (3 * k - 1) := by
      rw [hsub, ← Nat.cast_mul] at h2; exact_mod_cast h2
    omega
  have hpnk : pentagonal (-(k : ℤ)) = k * (3 * k + 1) / 2 := by
    have h2 := two_mul_natCast_pentagonal_neg (k : ℤ)
    have hnat : 2 * pentagonal (-(k : ℤ)) = k * (3 * k + 1) := by exact_mod_cast h2
    omega
  have hsign1 : ((k : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ k := by simp [Int.negOnePow_def]
  have hsign2 : ((-(k : ℤ)).negOnePow : ℤ) = (-1 : ℤ) ^ k := by
    rw [Int.negOnePow_neg]; simp [Int.negOnePow_def]
  rw [hjk, hpk, hpnk, hsign1, hsign2, pow_succ]
  split_ifs <;> ring

/-! ### Distinct parts and the staircase bijection -/

/-- Adding the staircase `k - 1, …, 0` preserves having exactly `k` nonempty rows. -/
private theorem colLen_zero_addStaircase_eq_iff (D : YoungDiagram) (k : ℕ) :
    (D.addStaircase k).colLen 0 = k ↔ D.colLen 0 = k := by
  cases k with
  | zero => simp
  | succ r =>
    have h1 : (D.addStaircase (r + 1)).rowLen r = D.rowLen r := by
      simp [YoungDiagram.betaNumber_def]
    have h2 : (D.addStaircase (r + 1)).rowLen (r + 1) = D.rowLen (r + 1) := by
      simp [YoungDiagram.betaNumber_def]
    have hpos (E : YoungDiagram) : E.colLen 0 = r + 1 ↔ 0 < E.rowLen r ∧ E.rowLen (r + 1) = 0 := by
      rw [YoungDiagram.rowLen_pos_iff, YoungDiagram.rowLen_eq_zero_iff]
      omega
    rw [hpos, hpos, h1, h2]

/-- A partition has distinct parts if and only if the nonempty rows of its Young diagram strictly
decrease in length. -/
private theorem mem_distincts_iff_strictAntiOn_rowLen {n : ℕ} (μ : n.Partition) :
    μ ∈ Nat.Partition.distincts n ↔
      StrictAntiOn (YoungDiagram.ofPartition μ).rowLen (Set.Iio μ.parts.card) := by
  set E := YoungDiagram.ofPartition μ
  have hparts : μ.parts = (Finset.range μ.parts.card).val.map E.rowLen := by
    rw [← YoungDiagram.colLen_zero_ofPartition μ, ← YoungDiagram.coe_rowLens E,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  rw [Nat.Partition.distincts, mem_filter, and_iff_right (mem_univ μ)]
  conv_lhs => rw [hparts]
  rw [Multiset.nodup_map_iff_inj_on (Finset.range μ.parts.card).nodup]
  constructor
  · intro hinj a ha b hb hab
    exact lt_of_le_of_ne (E.rowLen_anti a b hab.le) fun heq ↦
      hab.ne' (hinj b (Finset.mem_range.mpr hb) a (Finset.mem_range.mpr ha) heq)
  · intro hanti a ha b hb heq
    exact hanti.injOn (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq

/-- **Stanley's Proposition 1.8.6(c) (staircase bijection)**: partitions of `m + k * (k + 1) / 2`
into `k` distinct parts are equinumerous with partitions of `m` into at most `k` parts. -/
theorem card_distincts_card_eq (m k : ℕ) :
    #{μ ∈ Nat.Partition.distincts (m + k * (k + 1) / 2) | μ.parts.card = k} =
      #{ν : m.Partition | ν.parts.card ≤ k} := by
  have hcol : #{ρ : (m + k).Partition | ρ.parts.card = k} =
      #{ν : m.Partition | ν.parts.card ≤ k} := by
    simpa only [Fintype.card_subtype] using
      Fintype.card_congr (Nat.Partition.removeFirstColumnEquiv m k)
  have htri : m + k + k.choose 2 = m + k * (k + 1) / 2 := by
    have hch : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm] at hch
    omega
  let f (ρ : (m + k).Partition) : (m + k * (k + 1) / 2).Partition :=
    ((YoungDiagram.ofPartition ρ).addStaircase k).toPartition (by simp [htri])
  rw [← hcol]
  symm
  refine Finset.card_bij (fun ρ _ ↦ f ρ) ?_ ?_ ?_
  · intro ρ hρ
    have hcard : ((YoungDiagram.ofPartition ρ).addStaircase k).colLen 0 = k :=
      (colLen_zero_addStaircase_eq_iff _ k).mpr <| by
        rw [YoungDiagram.colLen_zero_ofPartition]
        exact (mem_filter.mp hρ).right
    have hpcard : (f ρ).parts.card = k := by
      simp only [f, ← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition,
        hcard]
    refine mem_filter.mpr ⟨(mem_distincts_iff_strictAntiOn_rowLen _).mpr ?_, hpcard⟩
    simp only [f, YoungDiagram.ofPartition_toPartition, hpcard]
    exact YoungDiagram.mem_range_addStaircase_iff.mp ⟨YoungDiagram.ofPartition ρ, rfl⟩
  · intro ρ₁ _ ρ₂ _ heq
    have hd := congrArg YoungDiagram.ofPartition heq
    simp only [f, YoungDiagram.ofPartition_toPartition] at hd
    exact YoungDiagram.ofPartition_injective (YoungDiagram.addStaircase_injective k hd)
  · intro μ hμ
    obtain ⟨hdist, hcard⟩ := mem_filter.mp hμ
    obtain ⟨D, hD⟩ := YoungDiagram.mem_range_addStaircase_iff.mpr <|
      hcard ▸ (mem_distincts_iff_strictAntiOn_rowLen μ).mp hdist
    dsimp only at hD
    have hDcard : D.card = m + k := by
      have hc := congrArg YoungDiagram.card hD
      simp only [YoungDiagram.card_addStaircase, YoungDiagram.card_ofPartition] at hc
      omega
    refine ⟨D.toPartition hDcard, mem_filter.mpr ⟨mem_univ _, ?_⟩,
      YoungDiagram.ofPartition_injective (by simp [f, hD])⟩
    rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition hDcard]
    exact (colLen_zero_addStaircase_eq_iff D k).mp <| by
      rw [hD, YoungDiagram.colLen_zero_ofPartition, hcard]

end TauCeti
