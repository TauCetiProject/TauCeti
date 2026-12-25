/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Ring.QPochhammer.Basic

import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Sort

/-!
# Partitions by number of parts, Euler's recurrence, and distinct-parts staircase

This file develops the enumeration of integer partitions by number of parts (`TauCeti.partsCount`),
Euler's pentagonal recurrence for the partition function `p(n)`, and Stanley's staircase bijection
for partitions into distinct parts:

* **Partitions into `k` parts** (`TauCeti.partsCount`): boundary values, total sum
  `∑ k ∈ range (n + 1), p_k(n) = p(n)`, the bijective recurrence
  `p_{k + 1}(n + 1) = p_k(n) + p_{k + 1}(n - k)` (`TauCeti.partsCount_succ_succ`), and the
  generating-function identity `(∑_n p_k(n) X^n) * (X; X)_k = X^k` over every commutative ring
  (`TauCeti.partsCount_series_mul_qPochhammer`).
* **Euler's pentagonal recurrence** (`TauCeti.card_partition_eq_sum_pentagonal`): for every
  `n ≥ 1`, in `ℤ`,
  `p(n) = ∑ k ∈ Icc 1 n, (-1) ^ (k + 1) * (p(n - k(3k - 1)/2) + p(n - k(3k + 1)/2))`
  (with out-of-range terms taken as `0`), deduced from `P(X) * pentagonalSeries ℤ = 1`.
* **Staircase bijection for distinct parts** (`TauCeti.card_distincts_card_eq`): subtracting
  `k, k - 1, …, 1` from the parts in decreasing order gives a bijection between partitions of
  `m + k (k + 1) / 2` into `k` distinct parts and partitions of `m` into at most `k` parts.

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

/-- Auxiliary partition `(1, …, 1)` of `n` into `n` ones. -/
private def onesPartition (n : ℕ) : n.Partition where
  parts := Multiset.replicate n 1
  parts_pos {p} hp := by rw [Multiset.eq_of_mem_replicate hp]; exact one_pos
  parts_sum := by simp

/-- Only the empty partition of `0` has `0` parts. -/
@[simp]
theorem partsCount_zero_right (n : ℕ) : partsCount n 0 = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    have h : (univ.filter fun μ : (0 : ℕ).Partition ↦ μ.parts.card = 0) =
        {Nat.Partition.indiscrete 0} := by
      ext μ
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ by subst h; simp⟩
    rw [partsCount, h, card_singleton, ite_eq_left rfl]
  · have h : (univ.filter fun μ : n.Partition ↦ μ.parts.card = 0) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro μ hμ
      have h0 : μ.parts = 0 := Multiset.card_eq_zero.1 (mem_filter.1 hμ).2
      exact hn (by simpa [h0] using μ.parts_sum.symm)
    rw [partsCount, h, card_empty, ite_eq_right hn]

/-- `p_k(0) = 1` if `k = 0` and `0` otherwise. -/
@[simp]
theorem partsCount_zero_left (k : ℕ) : partsCount 0 k = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h : (univ.filter fun μ : (0 : ℕ).Partition ↦ μ.parts.card = k) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro μ hμ
      have h0 : μ.parts = 0 := Multiset.eq_zero_iff_forall_notMem.2 fun p hp ↦ by
        have hp1 := μ.parts_pos hp; have hle := Multiset.le_sum_of_mem hp
        rw [μ.parts_sum] at hle; omega
      exact hk (by simpa [h0] using (mem_filter.1 hμ).2.symm)
    rw [partsCount, h, card_empty, ite_eq_right hk]

/-- If `n < k`, no partition of `n` has `k` parts because every part is positive. -/
theorem partsCount_eq_zero_of_lt {n k : ℕ} (h : n < k) : partsCount n k = 0 := by
  rw [partsCount, card_eq_zero, filter_eq_empty_iff]
  intro μ _ hcard
  have hle : μ.parts.card ≤ μ.parts.sum := by
    have := Multiset.card_nsmul_le_sum (s := μ.parts) (a := 1) (fun p hp ↦ μ.parts_pos hp)
    simpa using this
  rw [hcard, μ.parts_sum] at hle
  omega

/-- Every positive integer `n` has a unique partition into `1` part, namely `(n)`. -/
@[simp]
theorem partsCount_one_right {n : ℕ} (hn : 1 ≤ n) : partsCount n 1 = 1 := by
  have hind : (Nat.Partition.indiscrete n).parts = {n} := by
    simp [Nat.Partition.indiscrete, Nat.Partition.ofSums, show n ≠ 0 by omega]
  have h : (univ.filter fun μ : n.Partition ↦ μ.parts.card = 1) =
      {Nat.Partition.indiscrete n} := by
    ext μ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hcard
      obtain ⟨p, hp⟩ := Multiset.card_eq_one.1 hcard
      have hpn : p = n := by simpa [hp] using μ.parts_sum
      ext q
      rw [hp, hpn, hind]
    · rintro rfl
      simp [hind]
  rw [partsCount, h, card_singleton]

/-- Every `n` has a unique partition into `n` parts, namely `(1, …, 1)`. -/
@[simp]
theorem partsCount_self (n : ℕ) : partsCount n n = 1 := by
  have h : (univ.filter fun μ : n.Partition ↦ μ.parts.card = n) = {onesPartition n} := by
    ext μ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hcard
      have hall : ∀ p ∈ μ.parts, p = 1 := by
        by_contra! hex
        obtain ⟨p, hp, hne⟩ := hex
        have hp2 : 2 ≤ p := by have := μ.parts_pos hp; omega
        have hsum : (μ.parts.erase p).sum + p = μ.parts.sum := by
          simpa [add_comm] using congrArg Multiset.sum (Multiset.cons_erase hp)
        have hrest : (μ.parts.erase p).card ≤ (μ.parts.erase p).sum := by
          have := Multiset.card_nsmul_le_sum (s := μ.parts.erase p) (a := 1)
            (fun q hq ↦ μ.parts_pos (Multiset.mem_of_mem_erase hq))
          simpa using this
        have hce : (μ.parts.erase p).card + 1 = n := by
          rw [Multiset.card_erase_of_mem hp, hcard]
          have hpos := Multiset.card_pos_iff_exists_mem.2 ⟨p, hp⟩
          rw [hcard] at hpos; exact Nat.sub_add_cancel hpos
        rw [μ.parts_sum] at hsum; omega
      ext q
      simp only [onesPartition, Multiset.count_replicate]
      by_cases hq : q = 1
      · subst hq
        have h1 : μ.parts = Multiset.replicate μ.parts.card 1 :=
          Multiset.eq_replicate.2 ⟨rfl, fun p hp ↦ hall p hp⟩
        rw [h1, Multiset.count_replicate_self, hcard]; simp
      · rw [ite_eq_right (Ne.symm hq)]
        exact Multiset.count_eq_zero.2 fun hmem ↦ hq (hall q hmem)
    · rintro rfl
      simp [onesPartition]
  rw [partsCount, h, card_singleton]

/-- Summing `p_k(n)` over `k ≤ n` recovers the total partition count `p(n)`. -/
theorem sum_partsCount (n : ℕ) :
    ∑ k ∈ range (n + 1), partsCount n k = Fintype.card n.Partition := by
  have hmaps : ∀ μ ∈ (univ : Finset n.Partition), μ.parts.card ∈ range (n + 1) := by
    intro μ _
    rw [mem_range, Nat.lt_succ_iff]
    have := Multiset.card_nsmul_le_sum (s := μ.parts) (a := 1) (fun p hp ↦ μ.parts_pos hp)
    simpa [μ.parts_sum] using this
  rw [← card_univ, card_eq_sum_card_fiberwise hmaps]
  rfl

/-- Bijection between partitions of `n + 1` into `k + 1` parts containing `1` and partitions of `n`
into `k` parts, by erasing one part equal to `1`. -/
private theorem card_partsCount_mem_one (n k : ℕ) :
    #((univ.filter fun μ : (n + 1).Partition ↦ μ.parts.card = k + 1).filter
        fun μ ↦ 1 ∈ μ.parts) = partsCount n k := by
  refine Finset.card_bij
    (fun μ hμ ↦
      { parts := μ.parts.erase 1
        parts_pos := fun hp ↦ μ.parts_pos (Multiset.mem_of_mem_erase hp)
        parts_sum := by
          have h1 : 1 ∈ μ.parts := (mem_filter.1 hμ).2
          have hsum : (μ.parts.erase 1).sum + 1 = μ.parts.sum := by
            simpa [add_comm] using congrArg Multiset.sum (Multiset.cons_erase h1)
          rw [μ.parts_sum] at hsum; omega })
    (fun μ hμ ↦ ?_) (fun μ₁ hμ₁ μ₂ hμ₂ heq ↦ ?_) (fun ν hν ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hμ ⊢
    rw [Multiset.card_erase_of_mem hμ.2, hμ.1]; simp
  · have h1 : 1 ∈ μ₁.parts := (mem_filter.1 hμ₁).2
    have h2 : 1 ∈ μ₂.parts := (mem_filter.1 hμ₂).2
    have he : μ₁.parts.erase 1 = μ₂.parts.erase 1 := congrArg Nat.Partition.parts heq
    ext p
    simpa [Multiset.cons_erase h1, Multiset.cons_erase h2] using
      congrArg (fun s : Multiset ℕ ↦ (1 ::ₘ s).count p) he
  · simp only [mem_filter, mem_univ, true_and] at hν
    let μ : (n + 1).Partition :=
      { parts := 1 ::ₘ ν.parts
        parts_pos := fun hp ↦ by
          rcases Multiset.mem_cons.1 hp with rfl | hp'
          · exact one_pos
          · exact ν.parts_pos hp'
        parts_sum := by simp [ν.parts_sum, add_comm] }
    refine ⟨μ, ?_, by ext p; simp [μ]⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by simp [μ, hν], Multiset.mem_cons_self 1 _⟩

/-- Subtracting `1` from every element of a multiset of positive integers lowers its sum by its
cardinality. -/
private theorem sum_map_sub_one {s : Multiset ℕ} (hpos : ∀ p ∈ s, 1 ≤ p) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have ha := hpos a (Multiset.mem_cons_self a s)
    have hs := ih fun p hp ↦ hpos p (Multiset.mem_cons_of_mem hp)
    omega

/-- Adding `1` to every element of a multiset raises its sum by its cardinality. -/
private theorem sum_map_add_one (s : Multiset ℕ) : (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]; omega

/-- Bijection between partitions of `n + 1` into `k + 1` parts with no part `1` and partitions of
`n - k` into `k + 1` parts, by subtracting `1` from every part. -/
private theorem card_partsCount_notMem_one (n k : ℕ) :
    #((univ.filter fun μ : (n + 1).Partition ↦ μ.parts.card = k + 1).filter
        fun μ ↦ 1 ∉ μ.parts) = partsCount (n - k) (k + 1) := by
  by_cases hkn : n < k
  · rw [Nat.sub_eq_zero_of_le hkn.le, partsCount_zero_left, ite_eq_right (Nat.succ_ne_zero k),
      card_eq_zero, filter_eq_empty_iff]
    intro μ hμ h1
    have hcard : μ.parts.card = k + 1 := (mem_filter.1 hμ).2
    have hge2 : ∀ p ∈ μ.parts, 2 ≤ p := fun p hp ↦ by
      have hp1 := μ.parts_pos hp; have hne : p ≠ 1 := fun heq ↦ h1 (heq ▸ hp); omega
    have hsum := Multiset.card_nsmul_le_sum (s := μ.parts) (a := 2) hge2
    rw [smul_eq_mul, hcard, μ.parts_sum] at hsum; omega
  · push Not at hkn
    refine Finset.card_bij
      (fun μ hμ ↦
        { parts := μ.parts.map (· - 1)
          parts_pos := fun hp ↦ by
            obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
            have hq1 := μ.parts_pos hq
            have hne : q ≠ 1 := fun heq ↦ (mem_filter.1 hμ).2 (heq ▸ hq); omega
          parts_sum := by
            have hcard : μ.parts.card = k + 1 := (mem_filter.1 (mem_filter.1 hμ).1).2
            have hmap := sum_map_sub_one fun p hp ↦ μ.parts_pos hp
            rw [hcard, μ.parts_sum] at hmap; omega })
      (fun μ hμ ↦ by simp only [mem_filter, mem_univ, true_and] at hμ ⊢; simpa using hμ.1)
      (fun μ₁ _ μ₂ _ heq ↦ ?_) (fun ν hν ↦ ?_)
    · have hmap : μ₁.parts.map (· - 1) = μ₂.parts.map (· - 1) := congrArg Nat.Partition.parts heq
      have hrec (μ : (n + 1).Partition) : (μ.parts.map (· - 1)).map (· + 1) = μ.parts := by
        rw [Multiset.map_map]
        simpa using Multiset.map_congr rfl fun p hp ↦ Nat.sub_add_cancel (μ.parts_pos hp)
      ext p
      have hcnt := congrArg (fun s : Multiset ℕ ↦ (s.map (· + 1)).count p) hmap
      rwa [hrec μ₁, hrec μ₂] at hcnt
    · simp only [mem_filter, mem_univ, true_and] at hν
      let μ : (n + 1).Partition :=
        { parts := ν.parts.map (· + 1)
          parts_pos := fun hp ↦ by obtain ⟨q, _, rfl⟩ := Multiset.mem_map.1 hp; omega
          parts_sum := by rw [sum_map_add_one, ν.parts_sum, hν]; omega }
      refine ⟨μ, ?_, by ext p; simp [μ, Multiset.map_map]⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨by simp [μ, hν], fun h1 ↦ ?_⟩
      obtain ⟨q, hq, hq1⟩ := Multiset.mem_map.1 h1
      have := ν.parts_pos hq; omega

/-- **Recurrence for partitions by number of parts.** For all `n` and `k`,
`p_{k + 1}(n + 1) = p_k(n) + p_{k + 1}(n - k)` (with natural subtraction). -/
theorem partsCount_succ_succ (n k : ℕ) :
    partsCount (n + 1) (k + 1) = partsCount n k + partsCount (n - k) (k + 1) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun μ : (n + 1).Partition ↦ μ.parts.card = k + 1)
    (p := fun μ : (n + 1).Partition ↦ 1 ∈ μ.parts)
  rw [card_partsCount_mem_one, card_partsCount_notMem_one] at hsplit
  exact hsplit.symm

/-- Multiplying the generating series of `p_{k + 1}(n)` by `1 - X ^ (k + 1)` shifts to
`X * ∑ p_k(n) X^n`, encoding the recurrence `p_{k + 1}(n + 1) = p_k(n) + p_{k + 1}(n - k)`. -/
private theorem partsCount_series_succ_mul (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (partsCount n (k + 1) : R)) * (1 - (X : R⟦X⟧) ^ (k + 1)) =
      X * PowerSeries.mk (fun n ↦ (partsCount n k : R)) := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mul_X_pow']
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, partsCount_succ_succ m k, Nat.cast_add]
    by_cases hkm : k + 1 ≤ m + 1
    · rw [ite_eq_left hkm, PowerSeries.coeff_mk, show m + 1 - (k + 1) = m - k by omega]
      ring
    · rw [ite_eq_right hkm, show m - k = 0 by omega, partsCount_zero_left]
      simp

/-- **Generating series for partitions with exactly `k` parts**:
`(∑_n p_k(n) X^n) * (X; X)_k = X^k` over every commutative ring. -/
theorem partsCount_series_mul_qPochhammer (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (partsCount n k : R)) * qPochhammer (X : R⟦X⟧) X k = X ^ k := by
  induction k with
  | zero =>
    rw [qPochhammer_zero, mul_one, pow_zero]
    ext n
    simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [qPochhammer_succ, ← pow_succ', ← mul_assoc,
      mul_right_comm (PowerSeries.mk _) (qPochhammer _ _ k),
      partsCount_series_succ_mul, mul_assoc, ih, pow_succ']

/-! ### Euler's pentagonal recurrence -/

/-- Each Euler factor `1 - X ^ (i + 1)` inverts the geometric factor
`1 + Nat.Partition.genFunTerm (fun _ _ ↦ 1) (i + 1)` in `ℤ⟦X⟧`. -/
private theorem one_add_genFunTerm_mul_one_sub_X_pow (i : ℕ) :
    (1 + Nat.Partition.genFunTerm (fun _ _ ↦ (1 : ℤ)) (i + 1)) * (1 - (X : ℤ⟦X⟧) ^ (i + 1)) =
      1 := by
  have hcoeff (m : ℕ) :
      coeff m (1 + Nat.Partition.genFunTerm (fun _ _ ↦ (1 : ℤ)) (i + 1)) =
        if (i + 1) ∣ m then 1 else 0 := by
    rw [map_add, PowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm
      rw [coeff_zero_eq_constantCoeff, Nat.Partition.constantCoeff_genFunTerm, ite_eq_left rfl,
        ite_eq_left (dvd_zero _), add_zero]
    · rw [ite_eq_right hm, zero_add]
      by_cases hdvd : (i + 1) ∣ m
      · obtain ⟨j, rfl⟩ := hdvd
        have hj : j ≠ 0 := by rintro rfl; simp at hm
        rw [mul_comm (i + 1) j, Nat.Partition.coeff_genFunTerm _ (Nat.succ_ne_zero i) hj,
          ite_eq_left ⟨j, mul_comm _ _⟩]
      · rw [Nat.Partition.coeff_genFunTerm_eq_zero_of_not_dvd hdvd, ite_eq_right hdvd]
  ext m
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one, hcoeff m]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [ite_eq_right hm0]
    by_cases hle : i + 1 ≤ m
    · rw [ite_eq_left hle, hcoeff (m - (i + 1))]
      have hiff : (i + 1) ∣ m ↔ (i + 1) ∣ (m - (i + 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hle]
        exact Nat.dvd_add_self_right
      by_cases hd : (i + 1) ∣ m
      · rw [ite_eq_left hd, ite_eq_left (hiff.1 hd), sub_self]
      · rw [ite_eq_right hd, ite_eq_right (mt hiff.2 hd), sub_self]
    · have hnd : ¬(i + 1) ∣ m := fun hd ↦ hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd)
      simp [hle, hnd]

/-- The unrestricted integer partition series inverts `PowerSeries.pentagonalSeries ℤ`. -/
private theorem genFun_one_mul_pentagonalSeries :
    Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ)) * PowerSeries.pentagonalSeries ℤ = 1 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  open scoped PowerSeries.WithPiTopology in
  have h1 := Nat.Partition.hasProd_genFun (fun _ _ ↦ (1 : ℤ))
  open scoped PowerSeries.WithPiTopology in
  have h2 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  open scoped PowerSeries.WithPiTopology in
  have hmul : HasProd (fun _ : ℕ ↦ (1 : ℤ⟦X⟧))
      (Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ)) * PowerSeries.pentagonalSeries ℤ) := by
    convert h1.mul h2 with i
    exact (one_add_genFunTerm_mul_one_sub_X_pow i).symm
  exact hmul.unique hasProd_one

/-- For every `k : ℤ`, `|k| ≤ pentagonal k`. -/
private theorem natAbs_le_pentagonal (k : ℤ) : k.natAbs ≤ pentagonal k := by
  have h2 := two_mul_natCast_pentagonal k
  rcases k with (_ | n) | n
  · simp [pentagonal_def]
  · have : (2 : ℤ) * (pentagonal (n + 1) : ℤ) = (n + 1) * (3 * (n + 1) - 1) := by
      simpa using h2
    have hge : (2 : ℤ) * (n + 1) ≤ (n + 1) * (3 * (n + 1) - 1) := by nlinarith
    have : (n + 1 : ℤ) ≤ pentagonal (n + 1) := by linarith
    exact_mod_cast this
  · have hneg : (2 : ℤ) * (pentagonal (Int.negSucc n) : ℤ) =
        (n + 1 : ℤ) * (3 * (n + 1 : ℤ) + 1) := by
      have hne : (Int.negSucc n : ℤ) = -(n + 1 : ℤ) := by omega
      rw [hne] at h2 ⊢; linarith
    have hge : (2 : ℤ) * (n + 1 : ℤ) ≤ (n + 1 : ℤ) * (3 * (n + 1 : ℤ) + 1) := by nlinarith
    have : (n + 1 : ℤ) ≤ pentagonal (Int.negSucc n) := by linarith
    simpa [Int.natAbs_negSucc] using
      (show n + 1 ≤ pentagonal (Int.negSucc n) by exact_mod_cast this)

/-- Reindexing the degree-`n` coefficient of `pentagonalSeries ℤ * genFun 1` as a sum over
`k ∈ Icc (-n) n`. -/
private theorem coeff_pentagonal_mul_genFun_eq_sum_Icc (n : ℕ) :
    coeff n (PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ))) =
      ∑ k ∈ Icc (-(n : ℤ)) (n : ℤ),
        if pentagonal k ≤ n then
          k.negOnePow * (Fintype.card (Nat.Partition (n - pentagonal k)) : ℤ)
        else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (PowerSeries.pentagonalSeries ℤ) *
      coeff j (Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ))))]
  have hterm (m : ℕ) :
      coeff m (PowerSeries.pentagonalSeries ℤ) *
          coeff (n - m) (Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ))) =
        Function.extend pentagonal
          (fun k ↦ k.negOnePow * (Fintype.card (Nat.Partition (n - pentagonal k)) : ℤ)) 0 m := by
    have hgf (r : ℕ) :
        coeff r (Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ))) =
          (Fintype.card (Nat.Partition r) : ℤ) := by
      rw [Nat.Partition.coeff_genFun]; simp
    simp_rw [hgf]
    exact PowerSeries.coeff_pentagonalSeries_mul_eq_extend ℤ m
      (fun r ↦ (Fintype.card (Nat.Partition (n - r)) : ℤ))
  simp_rw [hterm]
  rw [← sum_filter_add_sum_filter_not (Icc (-(n : ℤ)) n) (fun k : ℤ ↦ pentagonal k ≤ n)]
  have hzero : ∑ k ∈ (Icc (-(n : ℤ)) n).filter (fun k : ℤ ↦ ¬pentagonal k ≤ n),
      (if pentagonal k ≤ n then
        k.negOnePow * (Fintype.card (Nat.Partition (n - pentagonal k)) : ℤ) else 0) = 0 :=
    sum_eq_zero fun k hk ↦ ite_eq_right (mem_filter.1 hk).2
  rw [hzero, add_zero]
  symm
  refine Finset.sum_of_injOn pentagonal pentagonal_injective.injOn ?_ ?_ ?_
  · intro k hk
    exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hk).2)
  · intro m hm hnot
    have hnotr : m ∉ Set.range pentagonal := by
      rintro ⟨k, rfl⟩
      apply hnot
      have hle : pentagonal k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
      have habs := natAbs_le_pentagonal k
      refine ⟨k, mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, hle⟩, rfl⟩ <;> omega
    exact Function.extend_apply' _ _ _ hnotr
  · intro k hk
    rw [ite_eq_left (mem_filter.1 hk).2, pentagonal_injective.extend_apply]

/-- Splitting a symmetric integer sum over `Icc (-n) n` into `0` and paired terms `k` and `-k`. -/
private theorem sum_Icc_neg_eq_zero_add_sum (n : ℕ) (f : ℤ → ℤ) :
    ∑ k ∈ Icc (-(n : ℤ)) (n : ℤ), f k =
      f 0 + ∑ k ∈ Icc 1 n, (f k + f (-k)) := by
  let pos : Finset ℤ := (Icc 1 n).image fun k : ℕ ↦ (k : ℤ)
  let neg : Finset ℤ := (Icc 1 n).image fun k : ℕ ↦ -(k : ℤ)
  have hdisj : Disjoint pos neg := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx1
    obtain ⟨b, _, hba⟩ := mem_image.1 hx2
    have ha1 := (mem_Icc.1 ha).1; omega
  have h0_not : (0 : ℤ) ∉ pos ∪ neg := by
    simp only [mem_union, mem_image, mem_Icc, not_or, not_exists, not_and, pos, neg]
    exact ⟨fun a ha _ ↦ by omega, fun a ha _ ↦ by omega⟩
  have hset : Icc (-(n : ℤ)) (n : ℤ) = insert 0 (pos ∪ neg) := by
    ext x
    simp only [mem_Icc, mem_insert, mem_union, mem_image, pos, neg]
    constructor
    · intro ⟨hx1, hx2⟩
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · right; right; exact ⟨(-x).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨a, ⟨h1, h2⟩, rfl⟩ | ⟨a, ⟨h1, h2⟩, rfl⟩) <;> omega
  rw [hset, sum_insert h0_not, sum_union hdisj,
    sum_image (fun _ _ _ _ h ↦ by omega), sum_image (fun _ _ _ _ h ↦ by omega), sum_add_distrib]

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
      Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ))) = 0 := by
    rw [mul_comm, genFun_one_mul_pentagonalSeries, PowerSeries.coeff_one,
      ite_eq_right (by omega)]
  rw [coeff_pentagonal_mul_genFun_eq_sum_Icc, sum_Icc_neg_eq_zero_add_sum] at h0
  have hp0 : pentagonal (0 : ℤ) = 0 := by simp [pentagonal_def]
  have hsum : ∑ k ∈ Icc 1 n,
      ((if pentagonal (k : ℤ) ≤ n then
          (k : ℤ).negOnePow * (Fintype.card (Nat.Partition (n - pentagonal (k : ℤ))) : ℤ) else 0) +
        (if pentagonal (-(k : ℤ)) ≤ n then
          (-(k : ℤ)).negOnePow *
            (Fintype.card (Nat.Partition (n - pentagonal (-(k : ℤ)))) : ℤ) else 0)) =
      -∑ k ∈ Icc 1 n, (-1 : ℤ) ^ (k + 1) *
        ((if k * (3 * k - 1) / 2 ≤ n then
            (Fintype.card (Nat.Partition (n - k * (3 * k - 1) / 2)) : ℤ) else 0) +
          (if k * (3 * k + 1) / 2 ≤ n then
            (Fintype.card (Nat.Partition (n - k * (3 * k + 1) / 2)) : ℤ) else 0)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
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
    rw [hpk, hpnk, hsign1, hsign2, pow_succ]
    split_ifs <;> ring
  simp only [hp0, Nat.zero_le, ↓reduceIte, Int.negOnePow_zero, Units.val_one, one_mul,
    Nat.sub_zero] at h0
  rw [hsum] at h0
  linarith

/-! ### Distinct parts and the staircase bijection -/

/-- The sum of the staircase `k, k - 1, …, 1` is `k * (k + 1) / 2`. -/
private theorem sum_ofFn_staircase (k : ℕ) :
    (List.ofFn fun i : Fin k ↦ k - i.val).sum = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.val_zero, Nat.sub_zero]
    have htail : (List.ofFn fun i : Fin k ↦ k + 1 - i.succ.val) =
        List.ofFn fun i : Fin k ↦ k - i.val := by
      congr 1; ext i; simp
    rw [htail, ih]
    have hring : (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) := by ring
    omega

/-- In a weakly decreasing list of natural numbers without duplicates, entries drop by at least `1`
at every step. -/
private theorem getElem_add_le_of_sortedGE_nodup {l : List ℕ} (hs : l.SortedGE) (hn : l.Nodup) :
    ∀ d i (hid : i + d < l.length), l[i + d] + d ≤ l[i]'(by omega) := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hid
    have hprev := ih i (by omega)
    have hge : l[i + d + 1]'(by omega) ≤ l[i + d]'(by omega) :=
      (List.pairwise_iff_getElem.1 hs.pairwise) (i + d) (i + d + 1)
        (by omega) (by omega) (by omega)
    have hne : l[i + d]'(by omega) ≠ l[i + d + 1]'(by omega) :=
      (List.pairwise_iff_getElem.1 hn) (i + d) (i + d + 1) (by omega) (by omega) (by omega)
    simp only [← Nat.add_assoc]
    omega

/-- A weakly decreasing list of positive distinct integers dominates the staircase
`l.length - i`. -/
private theorem sub_le_getElem_of_sortedGE_nodup {l : List ℕ} (hs : l.SortedGE) (hn : l.Nodup)
    (hpos : ∀ p ∈ l, 0 < p) {i : ℕ} (hi : i < l.length) :
    l.length - i ≤ l[i] := by
  have hstep := getElem_add_le_of_sortedGE_nodup hs hn (l.length - 1 - i) i (by omega)
  have hlast : 0 < l[l.length - 1]'(by omega) := hpos _ (List.getElem_mem _)
  have hidx : i + (l.length - 1 - i) = l.length - 1 := by omega
  simp only [hidx] at hstep
  omega

/-- A weakly decreasing list equals the decreasing sort of its underlying multiset. -/
private theorem multiset_sort_ge_of_sortedGE {l : List ℕ} (hs : l.SortedGE) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  have hperm : ((l : Multiset ℕ).sort (· ≥ ·)).Perm l :=
    Multiset.coe_eq_coe.1 (Multiset.sort_eq (l : Multiset ℕ) (· ≥ ·))
  have hpair1 : ((l : Multiset ℕ).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort (l : Multiset ℕ) (· ≥ ·)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hpair1 hs.pairwise

/-- Filtering zeros from a list of natural numbers preserves its sum. -/
private theorem sum_filter_ne_zero (u : List ℕ) : (u.filter (· ≠ 0)).sum = u.sum := by
  induction u with
  | nil => simp
  | cons a t ih =>
    rw [List.filter_cons]
    by_cases ha : a = 0
    · subst ha
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.sum_cons, zero_add]
      exact ih
    · simp only [ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte, List.sum_cons, ih]

/-- For a weakly decreasing list `r` of positive integers of length `≤ k`, filtering nonzero entries
from `List.ofFn (fun i : Fin k ↦ r.getD i 0)` recovers `r`. -/
private theorem filter_ne_zero_ofFn_getD {r : List ℕ} {k : ℕ} (hlen : r.length ≤ k)
    (hpos : ∀ p ∈ r, 0 < p) :
    (List.ofFn fun i : Fin k ↦ r.getD i.val 0).filter (· ≠ 0) = r := by
  have hsplit : (List.ofFn fun i : Fin k ↦ r.getD i.val 0) =
      r ++ List.replicate (k - r.length) 0 := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_append]
    split_ifs with hir
    · exact List.getD_eq_getElem _ _ hir
    · rw [List.getD_eq_default _ _ (not_lt.1 hir), List.getElem_replicate]
  rw [hsplit, List.filter_append]
  have hf1 : r.filter (· ≠ 0) = r :=
    List.filter_eq_self.2 fun x hx ↦ decide_eq_true (Nat.ne_of_gt (hpos x hx))
  have hf2 : (List.replicate (k - r.length) 0).filter (· ≠ 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx; rw [List.eq_of_mem_replicate hx]; decide
  rw [hf1, hf2, List.append_nil]

/-- For a weakly decreasing list `s` of length `k`, `getD` of `s.filter (· ≠ 0)` agrees with `s` on
every index `i < k`. -/
private theorem getD_filter_ne_zero_of_sortedGE {s : List ℕ} (hs : s.SortedGE) {i : ℕ}
    (hi : i < s.length) :
    (s.filter (· ≠ 0)).getD i 0 = s[i] := by
  have hprefix : ∀ u : List ℕ, u.SortedGE → ∃ t, u = u.filter (· ≠ 0) ++ t ∧ ∀ x ∈ t, x = 0 := by
    intro u
    induction u with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons a l ih =>
      intro hu
      have hl : l.SortedGE := List.sortedGE_iff_pairwise.2 (List.pairwise_cons.1 hu.pairwise).2
      obtain ⟨t, hlt, ht0⟩ := ih hl
      by_cases ha : a = 0
      · subst ha
        have hl0 : ∀ x ∈ l, x = 0 := fun x hx ↦
          Nat.eq_zero_of_le_zero ((List.pairwise_cons.1 hu.pairwise).1 x hx)
        have hf : (0 :: l).filter (· ≠ 0) = [] := by
          rw [List.filter_eq_nil_iff]
          rintro x hx; rcases List.mem_cons.1 hx with rfl | hxl
          · decide
          · rw [hl0 x hxl]; decide
        exact ⟨0 :: l, by rw [hf, List.nil_append], fun x hx ↦ by
          rcases List.mem_cons.1 hx with rfl | hxl <;> [rfl; exact hl0 x hxl]⟩
      · refine ⟨t, ?_, ht0⟩
        simp only [List.filter_cons, decide_eq_true ha, ↓reduceIte, List.cons_append]
        exact congrArg (a :: ·) hlt
  obtain ⟨t, hst, ht0⟩ := hprefix s hs
  by_cases hf : i < (s.filter (· ≠ 0)).length
  · rw [List.getD_eq_getElem _ _ hf]
    have hget := congrArg (fun l : List ℕ ↦ l.getD i 0) hst
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by rw [← hst]; exact hi),
      List.getElem_append_left hf] at hget
    exact hget.symm
  · rw [List.getD_eq_default _ _ (not_lt.1 hf)]
    have hget : s[i] = t[i - (s.filter (· ≠ 0)).length]'(by
        have := congrArg List.length hst; simp only [List.length_append] at this; omega) := by
      have h := congrArg (fun l : List ℕ ↦ l.getD i 0) hst
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by rw [← hst]; exact hi),
        List.getElem_append_right (not_lt.1 hf)] at h
      exact h
    exact (ht0 _ (hget ▸ List.getElem_mem _)).symm

/-- Forward staircase map: subtracts `k, k - 1, …, 1` from a partition of `m + k(k + 1)/2` into
`k` distinct parts and drops zeros. -/
private def staircaseSub {m k : ℕ} (μ : (m + k * (k + 1) / 2).Partition)
    (hdist : μ ∈ Nat.Partition.distincts (m + k * (k + 1) / 2)) (hcard : μ.parts.card = k) :
    m.Partition where
  parts := ((List.ofFn fun i : Fin k ↦
      (μ.parts.sort (· ≥ ·)).getD i.val 0 - (k - i.val)).filter (· ≠ 0) : Multiset ℕ)
  parts_pos {p} hp := by
    have hmem : p ∈ (List.ofFn fun i : Fin k ↦
        (μ.parts.sort (· ≥ ·)).getD i.val 0 - (k - i.val)).filter (· ≠ 0) :=
      Multiset.mem_coe.1 hp
    exact Nat.pos_of_ne_zero (of_decide_eq_true (List.mem_filter.1 hmem).2)
  parts_sum := by
    let l := μ.parts.sort (· ≥ ·)
    have hlen : l.length = k := by simp [l, hcard]
    have hs : l.SortedGE := List.sortedGE_iff_pairwise.2 (Multiset.pairwise_sort μ.parts (· ≥ ·))
    have hn : l.Nodup := by
      have hnd : μ.parts.Nodup := by simpa [Nat.Partition.distincts] using hdist
      exact Multiset.coe_nodup.1 (by simpa [l] using hnd)
    have hpos : ∀ p ∈ l, 0 < p := fun p hp ↦ μ.parts_pos (by simpa [l] using hp)
    have hadd : (List.ofFn fun i : Fin k ↦ l.getD i.val 0 - (k - i.val)).sum +
        (List.ofFn fun i : Fin k ↦ k - i.val).sum =
        (List.ofFn fun i : Fin k ↦ l.getD i.val 0).sum := by
      have hpw (i : Fin k) : l.getD i.val 0 - (k - i.val) + (k - i.val) = l.getD i.val 0 := by
        have hi : i.val < l.length := by omega
        rw [List.getD_eq_getElem _ _ hi]
        exact Nat.sub_add_cancel
          (by simpa [hlen] using sub_le_getElem_of_sortedGE_nodup hs hn hpos hi)
      simp only [List.sum_ofFn]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hpw i
    have hl_eq : (List.ofFn fun i : Fin k ↦ l.getD i.val 0) = l :=
      List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
        rw [List.getElem_ofFn, List.getD_eq_getElem _ _ (by omega)]
    have hlsum : l.sum = m + k * (k + 1) / 2 := by
      have : (l : Multiset ℕ).sum = μ.parts.sum := by simp [l]
      simpa [μ.parts_sum] using this
    rw [Multiset.sum_coe]
    change ((List.ofFn fun i : Fin k ↦ l.getD i.val 0 - (k - i.val)).filter (· ≠ 0)).sum = m
    rw [sum_filter_ne_zero]
    rw [sum_ofFn_staircase, hl_eq, hlsum] at hadd
    omega

/-- Inverse staircase map: pads a partition of `m` into at most `k` parts with zeros to length `k`
and adds `k, k - 1, …, 1`. -/
private def staircaseAdd {m k : ℕ} (ν : m.Partition) (hcard : ν.parts.card ≤ k) :
    (m + k * (k + 1) / 2).Partition where
  parts :=
    (List.ofFn fun i : Fin k ↦ (ν.parts.sort (· ≥ ·)).getD i.val 0 + (k - i.val) : Multiset ℕ)
  parts_pos {p} hp := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hp)
    omega
  parts_sum := by
    let r := ν.parts.sort (· ≥ ·)
    have hlen : r.length ≤ k := by simpa [r] using hcard
    have hadd : (List.ofFn fun i : Fin k ↦ r.getD i.val 0 + (k - i.val)).sum =
        (List.ofFn fun i : Fin k ↦ r.getD i.val 0).sum +
          (List.ofFn fun i : Fin k ↦ k - i.val).sum := by
      simp only [List.sum_ofFn, Finset.sum_add_distrib]
    have hsplit : (List.ofFn fun i : Fin k ↦ r.getD i.val 0) =
        r ++ List.replicate (k - r.length) 0 := by
      refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
      rw [List.getElem_ofFn, List.getElem_append]
      split_ifs with hir
      · exact List.getD_eq_getElem _ _ hir
      · rw [List.getD_eq_default _ _ (not_lt.1 hir), List.getElem_replicate]
    have hrsum : r.sum = m := by
      have : (r : Multiset ℕ).sum = ν.parts.sum := by simp [r]
      simpa [ν.parts_sum] using this
    rw [Multiset.sum_coe, hadd, hsplit, List.sum_append, List.sum_replicate, smul_zero, add_zero,
      hrsum, sum_ofFn_staircase]

/-- The list produced by `staircaseAdd` is strictly decreasing (hence `SortedGE` and `Nodup`). -/
private theorem staircaseAdd_list_sortedGE_nodup {m k : ℕ} (ν : m.Partition) :
    let b := List.ofFn fun i : Fin k ↦ (ν.parts.sort (· ≥ ·)).getD i.val 0 + (k - i.val)
    b.SortedGE ∧ b.Nodup := by
  intro b
  let r := ν.parts.sort (· ≥ ·)
  have hr : r.SortedGE := List.sortedGE_iff_pairwise.2 (Multiset.pairwise_sort ν.parts (· ≥ ·))
  have hanti : ∀ i j, i < j → r.getD j 0 ≤ r.getD i 0 := by
    intro i j hij
    by_cases hjr : j < r.length
    · rw [List.getD_eq_getElem _ _ (hij.trans hjr), List.getD_eq_getElem _ _ hjr]
      exact (List.pairwise_iff_getElem.1 hr.pairwise) i j (hij.trans hjr) hjr hij
    · rw [List.getD_eq_default _ _ (not_lt.1 hjr)]; exact Nat.zero_le _
  have hstrict : b.Pairwise (· > ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [b, List.length_ofFn] at hi hj
    simp only [b, List.getElem_ofFn]
    have := hanti i j hij
    change r.getD j 0 + (k - j) < r.getD i 0 + (k - i)
    omega
  exact ⟨List.sortedGE_iff_pairwise.2 (hstrict.imp fun h ↦ h.le),
    hstrict.imp fun h ↦ Nat.ne_of_gt h⟩

/-- Left inverse of the staircase bijection: adding the staircase back recovers `μ`. -/
private theorem staircaseAdd_staircaseSub {m k : ℕ} (μ : (m + k * (k + 1) / 2).Partition)
    (hd : μ ∈ Nat.Partition.distincts (m + k * (k + 1) / 2)) (hc : μ.parts.card = k) :
    staircaseAdd (staircaseSub μ hd hc) ((List.length_filter_le _ _).trans (by simp)) = μ := by
  let l := μ.parts.sort (· ≥ ·)
  have hlen : l.length = k := by simp [l, hc]
  have hs : l.SortedGE := List.sortedGE_iff_pairwise.2 (Multiset.pairwise_sort μ.parts (· ≥ ·))
  have hn : l.Nodup := by
    have hnd : μ.parts.Nodup := by simpa [Nat.Partition.distincts] using hd
    exact Multiset.coe_nodup.1 (by simpa [l] using hnd)
  have hpos : ∀ p ∈ l, 0 < p := fun p hp ↦ μ.parts_pos (by simpa [l] using hp)
  let s := List.ofFn fun i : Fin k ↦ l.getD i.val 0 - (k - i.val)
  have hs_ge : s.SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [s, List.length_ofFn] at hi hj
    simp only [s, List.getElem_ofFn, List.getD_eq_getElem _ _ (show i < l.length by omega),
      List.getD_eq_getElem _ _ (show j < l.length by omega)]
    have hstep := getElem_add_le_of_sortedGE_nodup hs hn (j - i) i (by omega)
    have hidx : i + (j - i) = j := by omega
    simp only [hidx] at hstep; omega
  have hsort : (staircaseSub μ hd hc).parts.sort (· ≥ ·) = s.filter (· ≠ 0) :=
    multiset_sort_ge_of_sortedGE (List.sortedGE_iff_pairwise.2 (hs_ge.pairwise.filter _))
  ext p
  have hlist : (List.ofFn fun i : Fin k ↦
      ((staircaseSub μ hd hc).parts.sort (· ≥ ·)).getD i.val 0 + (k - i.val)) = l := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    rw [hsort, getD_filter_ne_zero_of_sortedGE hs_ge (by simp [s, hi])]
    simp only [s, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact Nat.sub_add_cancel
      (by simpa [hlen] using sub_le_getElem_of_sortedGE_nodup hs hn hpos (by omega))
  simp only [staircaseAdd, hlist, l, Multiset.sort_eq]

/-- Right inverse of the staircase bijection: subtracting the staircase back recovers `ν`. -/
private theorem staircaseSub_staircaseAdd {m k : ℕ} (ν : m.Partition) (hc : ν.parts.card ≤ k)
    (hd : staircaseAdd ν hc ∈ Nat.Partition.distincts (m + k * (k + 1) / 2))
    (hck : (staircaseAdd ν hc).parts.card = k) :
    staircaseSub (staircaseAdd ν hc) hd hck = ν := by
  obtain ⟨hge, _⟩ := staircaseAdd_list_sortedGE_nodup (k := k) ν
  have hsort : (staircaseAdd ν hc).parts.sort (· ≥ ·) =
      List.ofFn fun i : Fin k ↦ (ν.parts.sort (· ≥ ·)).getD i.val 0 + (k - i.val) :=
    multiset_sort_ge_of_sortedGE hge
  ext p
  have hlist : (List.ofFn fun i : Fin k ↦
      ((staircaseAdd ν hc).parts.sort (· ≥ ·)).getD i.val 0 - (k - i.val)).filter (· ≠ 0) =
      ν.parts.sort (· ≥ ·) := by
    have hsub : (List.ofFn fun i : Fin k ↦
        ((staircaseAdd ν hc).parts.sort (· ≥ ·)).getD i.val 0 - (k - i.val)) =
        List.ofFn fun i : Fin k ↦ (ν.parts.sort (· ≥ ·)).getD i.val 0 := by
      congr 1; ext i
      rw [hsort, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, Nat.add_sub_cancel]
    rw [hsub]
    exact filter_ne_zero_ofFn_getD (by simpa using hc) (fun q hq ↦ ν.parts_pos (by simpa using hq))
  simp only [staircaseSub, hlist, Multiset.sort_eq]

/-- **Stanley's Proposition 1.8.6(c) (staircase bijection)**: partitions of `m + k * (k + 1) / 2`
into `k` distinct parts are equinumerous with partitions of `m` into at most `k` parts. -/
theorem card_distincts_card_eq (m k : ℕ) :
    #{μ ∈ Nat.Partition.distincts (m + k * (k + 1) / 2) | μ.parts.card = k} =
      #{ν : m.Partition | ν.parts.card ≤ k} := by
  refine Finset.card_nbij'
    (fun μ ↦ if h : μ ∈ Nat.Partition.distincts (m + k * (k + 1) / 2) ∧ μ.parts.card = k then
      staircaseSub μ h.1 h.2 else onesPartition m)
    (fun ν ↦ if h : ν.parts.card ≤ k then staircaseAdd ν h else
      onesPartition (m + k * (k + 1) / 2))
    ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨hd, hc⟩ := mem_filter.1 hμ
    dsimp only; rw [dite_eq_left (⟨hd, hc⟩ : _ ∧ _)]
    exact mem_filter.2 ⟨mem_univ _, (List.length_filter_le _ _).trans (by simp)⟩
  · intro ν hν
    have hc : ν.parts.card ≤ k := (mem_filter.1 hν).2
    dsimp only; rw [dite_eq_left hc]
    obtain ⟨_, hnd⟩ := staircaseAdd_list_sortedGE_nodup (k := k) ν
    refine mem_filter.2 ⟨?_, by simp [staircaseAdd]⟩
    simp only [Nat.Partition.distincts, mem_filter, mem_univ, true_and]
    exact Multiset.coe_nodup.2 hnd
  · intro μ hμ
    obtain ⟨hd, hc⟩ := mem_filter.1 hμ
    have hle : (staircaseSub μ hd hc).parts.card ≤ k :=
      (List.length_filter_le _ _).trans (by simp)
    dsimp only; rw [dite_eq_left (⟨hd, hc⟩ : _ ∧ _), dite_eq_left hle]
    exact staircaseAdd_staircaseSub μ hd hc
  · intro ν hν
    have hc : ν.parts.card ≤ k := (mem_filter.1 hν).2
    obtain ⟨_, hnd⟩ := staircaseAdd_list_sortedGE_nodup (k := k) ν
    have hd : staircaseAdd ν hc ∈ Nat.Partition.distincts (m + k * (k + 1) / 2) := by
      simp only [Nat.Partition.distincts, mem_filter, mem_univ, true_and]
      exact Multiset.coe_nodup.2 hnd
    have hck : (staircaseAdd ν hc).parts.card = k := by simp [staircaseAdd]
    dsimp only; rw [dite_eq_left hc, dite_eq_left (⟨hd, hck⟩ : _ ∧ _)]
    exact staircaseSub_staircaseAdd ν hc hd hck

end TauCeti
