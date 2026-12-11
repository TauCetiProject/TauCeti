/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Partial sums of a family with at most one nonzero term

If a family `u` in a seminormed group has at most one nonzero term, then every finite partial sum
is either the whole sum or zero, so it differs from `∑' i, u i` by at most `‖∑' i, u i‖ₑ`
(`Set.Subsingleton.enorm_sum_sub_tsum_le`). Such a uniform bound on the partial sums is what
dominated convergence needs to pass from pointwise to `Lᵖ` convergence of a sum of functions with
pairwise disjoint supports.

For families `f` and `y` in seminormed groups with `∑ i, ‖f i‖ * ‖y i‖` summable, the extended sum
`∑' i, ‖f i‖ₑ * ‖y i‖ₑ` is the extended real `ENNReal.ofReal (∑' i, ‖f i‖ * ‖y i‖)`
(`TauCeti.tsum_enorm_mul_enorm_eq_ofReal`).

For an absolutely summable sequence `r`, the sum of any injective subfamily `l ↦ r (φ l)` indexed
at or beyond `N` is bounded in norm by the tail `∑' k, ‖r (k + N)‖`
(`TauCeti.norm_tsum_comp_le_tsum_norm_add`).

A family whose finite partial sums are not Cauchy, for instance a non-summable family in a complete
space, has pairwise disjoint finite blocks whose sums all have norm at least some fixed `ε > 0`
(`TauCeti.exists_pairwise_disjoint_le_norm_sum_of_not_cauchySeq`). Each block is chosen disjoint
from the union of the previous ones, through Mathlib's `exists_seq_of_forall_finset_exists'`.
For sequences, the blocks can be chosen in successive intervals with strictly increasing endpoints
(`TauCeti.exists_strictMono_blocks_of_not_cauchySeq`). Their union supplies a subseries with
non-Cauchy partial sums, so unconditional summability is equivalent to conditional summability of
every subseries in its original order
(`TauCeti.summable_iff_forall_summable_conditional_subseries`).
The Cauchy criterion needs no completeness. This is the subseries test in Hytönen, van Neerven,
Veraar and Weis, *Analysis in Banach Spaces I*, §4.1, pp. 269–272.
-/

public section

/-- If a family has at most one nonzero term, each finite partial sum differs from the sum by at
most the extended norm of the sum. -/
theorem Set.Subsingleton.enorm_sum_sub_tsum_le {κ E : Type*} [SeminormedAddCommGroup E]
    {u : κ → E} (hu : (Function.support u).Subsingleton) (s : Finset κ) :
    ‖∑ i ∈ s, u i - ∑' i, u i‖ₑ ≤ ‖∑' i, u i‖ₑ := by
  classical
  rcases hu.eq_empty_or_singleton with h | ⟨i, h⟩
  · simp [Function.support_eq_empty_iff.1 h]
  have hi : ∀ j ≠ i, u j = 0 := Function.support_subset_iff'.1 h.subset
  rw [tsum_eq_single i hi, Finset.sum_eq_ite i fun j _ => hi j]
  split_ifs <;> simp

namespace TauCeti

/-- If `∑ i, ‖f i‖ * ‖y i‖` is summable, the extended sum `∑' i, ‖f i‖ₑ * ‖y i‖ₑ` is its real sum
viewed as an extended real. -/
theorem tsum_enorm_mul_enorm_eq_ofReal {ι G H : Type*} [SeminormedAddGroup G]
    [SeminormedAddGroup H] {f : ι → G} {y : ι → H}
    (hfy : Summable fun i ↦ ‖f i‖ * ‖y i‖) :
    ∑' i, ‖f i‖ₑ * ‖y i‖ₑ = ENNReal.ofReal (∑' i, ‖f i‖ * ‖y i‖) := by
  simp [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hfy, ENNReal.ofReal_mul]

/-- The sum of an injective subfamily of an absolutely summable sequence, indexed at or beyond `N`,
is bounded in norm by the tail of the sequence from `N` on. -/
theorem norm_tsum_comp_le_tsum_norm_add {E : Type*} [SeminormedAddCommGroup E] {r : ℕ → E}
    (hr : Summable fun k ↦ ‖r k‖) {φ : ℕ → ℕ} (hφ : Function.Injective φ) {N : ℕ}
    (hN : ∀ l, N ≤ φ l) :
    ‖∑' l, r (φ l)‖ ≤ ∑' k, ‖r (k + N)‖ := by
  have hrφ : Summable fun l ↦ ‖r (φ l)‖ := hr.comp_injective hφ
  have hinj : Function.Injective fun l ↦ φ l - N := fun l l' h ↦
    hφ (by have := hN l; have := hN l'; simp only at h; omega)
  refine (norm_tsum_le_tsum_norm hrφ).trans (hrφ.tsum_le_tsum_of_inj _ hinj
    (fun _ _ ↦ norm_nonneg _) (fun l ↦ by rw [Nat.sub_add_cancel (hN l)]) ?_)
  exact (summable_nat_add_iff (f := fun k ↦ ‖r k‖) N).2 hr

open Function in
/-- A family whose finite partial sums are not Cauchy has pairwise disjoint finite blocks whose
sums all have norm at least some fixed `ε > 0`. -/
theorem exists_pairwise_disjoint_le_norm_sum_of_not_cauchySeq {ι E : Type*}
    [SeminormedAddCommGroup E] {x : ι → E} (hx : ¬CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, x i) :
    ∃ ε > 0, ∃ t : ℕ → Finset ι, Pairwise (Disjoint on t) ∧ ∀ k, ε ≤ ‖∑ i ∈ t k, x i‖ := by
  classical
  rw [cauchySeq_finset_iff_vanishing_norm] at hx
  push Not at hx
  obtain ⟨ε, hε, hT⟩ := hx
  -- Each new block avoids the union of the finitely many blocks chosen before it.
  obtain ⟨t, htε, ht⟩ := exists_seq_of_forall_finset_exists'
    (fun t : Finset ι ↦ ε ≤ ‖∑ i ∈ t, x i‖) Disjoint fun s _ ↦ by
      obtain ⟨t, hts, htε⟩ := hT (s.biUnion id)
      exact ⟨t, htε, (Finset.disjoint_biUnion_left s id t).1 hts.symm⟩
  exact ⟨ε, hε, t, ht, htε⟩

open Finset in
/-- Failure of the finite-tail Cauchy criterion gives large finite subsums in successive,
disjoint intervals, with strictly increasing endpoints. -/
theorem exists_strictMono_blocks_of_not_cauchySeq {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E}
    (hx : ¬CauchySeq fun s : Finset ℕ ↦ ∑ i ∈ s, x i) :
    ∃ ε > 0, ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ t : ℕ → Finset ℕ,
      (∀ k, t k ⊆ Ico (n k) (n (k + 1))) ∧ ∀ k, ε ≤ ‖∑ i ∈ t k, x i‖ := by
  classical
  rw [cauchySeq_finset_iff_vanishing_norm] at hx
  push Not at hx
  obtain ⟨ε, hε, ht⟩ := hx
  have hb (N : ℕ) : ∃ t : Finset ℕ, (∀ i ∈ t, N ≤ i) ∧ ε ≤ ‖∑ i ∈ t, x i‖ := by
    obtain ⟨t, hdisj, hnorm⟩ := ht (range N)
    exact ⟨t, fun i hi ↦ Nat.le_of_not_lt fun h ↦
      Finset.disjoint_left.1 hdisj hi (mem_range.2 h), hnorm⟩
  choose b hbn hbe using hb
  let step (N : ℕ) := max (N + 1) ((b N).sup id + 1)
  let n (k : ℕ) := step^[k] 0
  have hn (k : ℕ) : n (k + 1) = step (n k) := Function.iterate_succ_apply' _ _ _
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hn]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  refine ⟨ε, hε, n, hmono, fun k ↦ b (n k), ?_, fun k ↦ hbe (n k)⟩
  intro k i hi
  rw [mem_Ico, hn]
  exact ⟨hbn _ i hi, lt_of_le_of_lt (Finset.le_sup (f := id) hi)
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))⟩

open Filter Finset
open scoped Topology

variable {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}

/-- Finite partial sums are Cauchy if and only if every subseries has Cauchy partial sums in
the original order. This criterion does not require the ambient space to be complete. -/
theorem cauchySeq_finset_iff_forall_cauchySeq_subseries :
    (CauchySeq fun s : Finset ℕ ↦ ∑ i ∈ s, x i) ↔
      ∀ a : ℕ → Bool, CauchySeq fun n ↦ ∑ i ∈ range n, if a i then x i else 0 := by
  classical
  constructor
  · intro hx a
    -- Restricting the finite-tail criterion to a subfamily preserves its bound.
    have htail := cauchySeq_finset_iff_vanishing_norm.1 hx
    have hc : CauchySeq fun s : Finset ℕ ↦ ∑ i ∈ s, if a i then x i else 0 := by
      refine cauchySeq_finset_iff_vanishing_norm.2 fun ε hε ↦ ?_
      obtain ⟨s, hs⟩ := htail ε hε
      refine ⟨s, fun t ht ↦ ?_⟩
      rw [← sum_filter]
      exact hs _ (ht.mono_left (filter_subset _ _))
    exact hc.comp_tendsto tendsto_finset_range
  · intro h
    by_contra hx
    obtain ⟨ε, hε, n, hn, t, ht, hnorm⟩ := exists_strictMono_blocks_of_not_cauchySeq hx
    let a (i : ℕ) : Bool := decide (∃ k, i ∈ t k)
    have heq (k : ℕ) :
        ∑ i ∈ Ico (n k) (n (k + 1)), (if a i then x i else 0) = ∑ i ∈ t k, x i := by
      have hfilter : (Ico (n k) (n (k + 1))).filter (fun i ↦ a i) = t k := by
        ext i
        simp only [mem_filter, mem_Ico, a, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hlo, hhi⟩, j, hij⟩
          have hj := mem_Ico.1 (ht j hij)
          have : j = k := by
            by_contra hne
            have hdisj : Disjoint (Set.Ico (n j) (n (j + 1)))
                (Set.Ico (n k) (n (k + 1))) := by
              simpa only [Order.succ_eq_add_one] using
                hn.monotone.pairwise_disjoint_on_Ico_succ hne
            exact Set.disjoint_left.1 hdisj (Set.mem_Ico.mpr hj)
              (Set.mem_Ico.mpr ⟨hlo, hhi⟩)
          simpa [this] using hij
        · intro hi
          exact ⟨mem_Ico.1 (ht k hi), k, hi⟩
      rw [← sum_filter, hfilter]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (h a) ε hε
    have hlarge : N ≤ n N := hn.id_le N
    have hdist := hN (n (N + 1)) (hlarge.trans (hn.monotone (Nat.le_succ N))) (n N) hlarge
    rw [dist_eq_norm, ← sum_Ico_eq_sub _ (hn.monotone (Nat.le_succ N)), heq] at hdist
    exact (not_lt_of_ge (hnorm N)) hdist

/-- Unconditional summability is equivalent to conditional summability of every subseries
in the original order. -/
theorem summable_iff_forall_summable_conditional_subseries [CompleteSpace E] :
    Summable x ↔ ∀ a : ℕ → Bool,
      Summable (fun i ↦ if a i then x i else 0) (SummationFilter.conditional ℕ) := by
  simp only [summable_conditional_nat_iff]
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_forall_cauchySeq_subseries]
  exact forall_congr' fun a ↦ ⟨cauchySeq_tendsto_of_complete,
    fun ⟨_, hz⟩ ↦ hz.cauchySeq⟩

end TauCeti
