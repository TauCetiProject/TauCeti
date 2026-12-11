/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Ordered subseries and unconditional summability

A sequence is unconditionally summable exactly when every subseries converges in its original
order. The converse follows by selecting separated finite blocks with large sums: the union of
the blocks gives one subseries whose partial sums are not Cauchy. The Cauchy version does not
require completeness.

In a real normed space, convergence of every signed series is an equivalent test. Averaging a
signed series with the original series recovers the corresponding subseries.

These are the subseries tests in Hytönen, van Neerven, Veraar and Weis,
*Analysis in Banach Spaces I*, §4.1, pp. 269–272.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}

/-- Failure of the finite-tail Cauchy criterion gives large finite subsums in successive,
disjoint intervals, with strictly increasing endpoints. -/
theorem exists_strictMono_blocks_of_not_cauchySeq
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
            apply le_antisymm <;> by_contra hle
            · have hkj : k + 1 ≤ j := by omega
              have := hn.monotone hkj
              omega
            · have hjk : j + 1 ≤ k := by omega
              have := hn.monotone hjk
              omega
          simpa [this] using hij
        · intro hi
          exact ⟨mem_Ico.1 (ht k hi), k, hi⟩
      rw [← sum_filter, hfilter]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (h a) ε hε
    have hlarge : N ≤ n N := hn.id_le N
    have hdist := hN (n (N + 1)) (hlarge.trans (hn.monotone (Nat.le_succ N))) (n N) hlarge
    rw [dist_eq_norm, ← sum_Ico_eq_sub _ (hn.monotone (Nat.le_succ N)), heq] at hdist
    exact (not_lt_of_ge (hnorm N)) hdist

/-- Unconditional summability is equivalent to convergence of every subseries in the original
order, allowing each subseries to have its own limit. -/
theorem summable_iff_forall_tendsto_subseries [CompleteSpace E] :
    Summable x ↔ ∀ a : ℕ → Bool, ∃ z, Tendsto
      (fun n ↦ ∑ i ∈ range n, if a i then x i else 0) atTop (𝓝 z) := by
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_forall_cauchySeq_subseries]
  exact forall_congr' fun a ↦ ⟨cauchySeq_tendsto_of_complete,
    fun ⟨_, hz⟩ ↦ hz.cauchySeq⟩

/-- In a complete real seminormed space, unconditional summability is equivalent to convergence
of every signed series in the original order. Complex spaces use restriction of scalars. -/
theorem summable_iff_forall_tendsto_signed [NormedSpace ℝ E] [CompleteSpace E] :
    Summable x ↔ ∀ a : ℕ → Bool, ∃ z, Tendsto
      (fun n ↦ ∑ i ∈ range n, if a i then x i else -x i) atTop (𝓝 z) := by
  classical
  constructor
  · intro hx a
    obtain ⟨u, hu⟩ := summable_iff_forall_tendsto_subseries.1 hx a
    obtain ⟨v, hv⟩ := summable_iff_forall_tendsto_subseries.1 hx (fun i ↦ !(a i))
    refine ⟨u - v, ?_⟩
    convert hu.sub hv using 1
    ext n
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    cases a i <;> simp
  · intro h
    obtain ⟨u, hu⟩ := h (fun _ ↦ true)
    simp only [↓reduceIte] at hu
    apply summable_iff_forall_tendsto_subseries.2
    intro a
    obtain ⟨v, hv⟩ := h a
    refine ⟨(1 / 2 : ℝ) • (u + v), ?_⟩
    convert (hu.add hv).const_smul (1 / 2 : ℝ) using 1
    ext n
    rw [← sum_add_distrib, smul_sum]
    apply sum_congr rfl
    intro i _
    cases a i <;> norm_num [← add_smul]

end TauCeti
