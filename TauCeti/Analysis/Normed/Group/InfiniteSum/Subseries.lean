/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fintype.Basic

/-!
# Unconditional convergence and ordered subseries

A sequence is unconditionally Cauchy exactly when the partial sums of each of its
subseries are Cauchy in the original order. In a complete space this characterizes
unconditional summability by convergence of every ordered subseries.

The obstruction is an ordered sequence of finite blocks with sums bounded away from
zero. Their union selects one subseries whose partial sums fail the Cauchy criterion.
No scalar multiplication or completeness is required for the Cauchy statement.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.1, pp. 269–272.
-/

public section

open Filter Finset Set Topology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}

/-- Failure of the unconditional Cauchy criterion yields nonempty finite blocks, ordered
strictly one after another, whose sums have norms uniformly bounded away from zero. -/
theorem exists_ordered_blocks_of_not_cauchySeq_finset
    (hf : ¬CauchySeq fun s : Finset ℕ ↦ ∑ i ∈ s, f i) :
    ∃ ε > 0, ∃ t : ℕ → Finset ℕ, (∀ k, (t k).Nonempty) ∧
      (∀ i j, i < j → ∀ a ∈ t i, ∀ b ∈ t j, a < b) ∧
      ∀ k, ε ≤ ‖∑ i ∈ t k, f i‖ := by
  classical
  rw [cauchySeq_finset_iff_vanishing_norm] at hf
  push Not at hf
  obtain ⟨ε, hε, htail⟩ := hf
  obtain ⟨t, ht, horder⟩ := exists_seq_of_forall_finset_exists
    (fun s : Finset ℕ ↦ ε ≤ ‖∑ i ∈ s, f i‖)
    (fun s t ↦ ∀ a ∈ s, ∀ b ∈ t, a < b) fun S _ ↦ by
      obtain ⟨t, hdisj, ht⟩ := htail (Finset.range ((S.biUnion id).sup id + 1))
      refine ⟨t, ht, fun s hs a ha b hb ↦ ?_⟩
      have haS : a ∈ S.biUnion id := mem_biUnion.mpr ⟨s, hs, ha⟩
      have hbS : (S.biUnion id).sup id + 1 ≤ b := by
        by_contra h
        exact disjoint_left.mp hdisj hb (mem_range.mpr (by omega))
      exact (le_sup (f := id) haS).trans_lt (by omega)
  refine ⟨ε, hε, t, fun k ↦ ?_, horder, ht⟩
  by_contra h
  have := ht k
  rw [Finset.not_nonempty_iff_eq_empty.mp h, sum_empty, norm_zero] at this
  exact hε.not_ge this

/-- A sequence is unconditionally Cauchy exactly when every subseries has Cauchy
partial sums in the original order. This holds in incomplete seminormed groups. -/
theorem cauchySeq_finset_iff_forall_cauchySeq_sum_indicator :
    (CauchySeq fun s : Finset ℕ ↦ ∑ i ∈ s, f i) ↔
      ∀ A : Set ℕ, CauchySeq fun n ↦ ∑ i ∈ Finset.range n, A.indicator f i := by
  classical
  constructor
  · intro hf A
    have hA : CauchySeq fun s : Finset ℕ ↦ ∑ i ∈ s, A.indicator f i := by
      refine cauchySeq_finset_iff_vanishing_norm.mpr fun ε hε ↦ ?_
      obtain ⟨s, hs⟩ := cauchySeq_finset_iff_vanishing_norm.mp hf ε hε
      refine ⟨s, fun t ht ↦ ?_⟩
      simpa only [Finset.sum_filter, Set.indicator_apply] using hs (t.filter (· ∈ A))
        (ht.mono_left (filter_subset _ _))
    exact hA.comp_tendsto tendsto_finset_range
  · intro h
    by_contra hf
    obtain ⟨ε, hε, t, ht, horder, hlarge⟩ :=
      exists_ordered_blocks_of_not_cauchySeq_finset hf
    let a (k : ℕ) := (t k).min' (ht k)
    let b (k : ℕ) := (t k).max' (ht k) + 1
    have ha : StrictMono a := fun i j hij ↦ horder i j hij _ (min'_mem _ _) _ (min'_mem _ _)
    let A : Set ℕ := ⋃ k, (t k : Set ℕ)
    have hblock (k : ℕ) :
        ∑ i ∈ Finset.Ico (a k) (b k), A.indicator f i = ∑ i ∈ t k, f i := by
      have heq : (Finset.Ico (a k) (b k)).filter (· ∈ A) = t k := by
        ext i
        simp only [mem_filter, Finset.mem_Ico, A, mem_iUnion, mem_coe]
        constructor
        · rintro ⟨⟨hai, hib⟩, j, hij⟩
          rcases lt_trichotomy j k with hj | rfl | hj
          · have := horder j k hj i hij (a k) ((t k).min'_mem (ht k))
            omega
          · exact hij
          · have := horder k j hj ((t k).max' (ht k)) ((t k).max'_mem (ht k)) i hij
            dsimp only [b] at hib
            omega
        · intro hi
          exact ⟨⟨min'_le _ _ hi, Nat.lt_succ_iff.mpr (le_max' _ _ hi)⟩, k, hi⟩
      simp only [Set.indicator_apply, ← Finset.sum_filter, heq]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (h A) ε hε
    have hab : a N ≤ b N := (min'_le _ _ (max'_mem _ _)).trans (Nat.le_succ _)
    have hsmall := hN (b N) ((ha.id_le N).trans hab) (a N) (ha.id_le N)
    rw [dist_eq_norm, ← sum_Ico_eq_sub _ hab, hblock] at hsmall
    exact (hlarge N).not_gt hsmall

/-- In a complete seminormed group, unconditional summability is equivalent to
convergence in the original order of every subseries. -/
theorem summable_iff_forall_exists_tendsto_sum_indicator [CompleteSpace E] :
    Summable f ↔ ∀ A : Set ℕ, ∃ x : E,
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, A.indicator f i) atTop (𝓝 x) := by
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_forall_cauchySeq_sum_indicator]
  exact forall_congr' fun A ↦ cauchy_map_iff_exists_tendsto

end TauCeti
