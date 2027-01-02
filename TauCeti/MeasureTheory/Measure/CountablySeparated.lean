/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Data.Set.MemPartition

/-!
# Measures on countably separated spaces

Let `t 0, t 1, …` be measurable sets that separate the points of a space. They generate the finite
partitions `memPartition t n`, each refining the one before, and the cells which contain a point
shrink to that point (`iInter_memPartitionSet_eq_singleton`). This file draws two conclusions for
measures.

## Main results

* `MeasureTheory.eventually_forall_memPartition_measure_lt`: if a finite measure has point masses
  smaller than `c`, then from some `n` on all cells of the `n`-th partition have mass smaller
  than `c`.
* `MeasureTheory.exists_antitone_measure_eq_top_of_nullSingletonClass`: for a measure with null
  singletons, a measurable set of infinite mass contains a decreasing sequence of measurable sets
  of infinite mass with empty intersection.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X : Type*} {t : ℕ → Set X}

namespace MeasureTheory

variable [MeasurableSpace X]

/-- Let `t` be a sequence of measurable sets that separates the points, and `μ` a finite measure
whose point masses are all smaller than `c`, with `c ≠ 0`. From some `n` on, every cell of the
partition `memPartition t n` has mass smaller than `c`. -/
theorem eventually_forall_memPartition_measure_lt (ht : ∀ n, MeasurableSet (t n))
    (hsep : ∀ x y, (∀ n, x ∈ t n ↔ y ∈ t n) → x = y) (μ : Measure X) [IsFiniteMeasure μ]
    {c : ℝ≥0∞} (hc : c ≠ 0) (h : ∀ x, μ {x} < c) :
    ∀ᶠ n in atTop, ∀ C ∈ memPartition t n, μ C < c := by
  -- `B n` is the union of the cells of mass at least `c`.
  let B (n : ℕ) : Set X := {x | c ≤ μ (memPartitionSet t n x)}
  have hBanti : Antitone B := fun m n hmn x hx ↦
    hx.trans (measure_mono (antitone_memPartitionSet t x hmn))
  have hBmeas (n : ℕ) : MeasurableSet (B n) := by
    have : B n = ⋃ C ∈ {C ∈ memPartition t n | c ≤ μ C}, C := by
      ext x
      simp only [B, mem_ofPred_eq, mem_iUnion, exists_prop]
      refine ⟨fun hx ↦ ⟨_, ⟨memPartitionSet_mem t n x, hx⟩, mem_memPartitionSet t n x⟩, ?_⟩
      rintro ⟨C, ⟨hC, hcC⟩, hxC⟩
      rwa [memPartitionSet_of_mem hC hxC]
    rw [this]
    exact .biUnion ((finite_memPartition t n).subset (sep_subset _ _)).countable
      fun C hC ↦ MeasurableSpace.measurableSet_memPartition ht n hC.1
  by_contra hcon
  rw [not_eventually] at hcon
  have hB (n : ℕ) : c ≤ μ (B n) := by
    obtain ⟨m, hnm, hm⟩ := frequently_atTop.1 hcon n
    push Not at hm
    obtain ⟨C, hC, hcC⟩ := hm
    exact hcC.trans (measure_mono fun x hx ↦ hBanti hnm <| by
      rwa [mem_ofPred_eq, memPartitionSet_of_mem hC hx])
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hBmeas n).nullMeasurableSet) hBanti
    ⟨0, measure_ne_top μ _⟩
  obtain ⟨x, hx⟩ : (⋂ n, B n).Nonempty := nonempty_of_measure_ne_zero (μ := μ)
    ((pos_iff_ne_zero.2 hc).trans_le (ge_of_tendsto' hlim hB)).ne'
  have hlimx := tendsto_measure_iInter_atTop (μ := μ)
    (fun n ↦ (MeasurableSpace.measurableSet_memPartitionSet ht n x).nullMeasurableSet)
    (antitone_memPartitionSet t x) ⟨0, measure_ne_top μ _⟩
  rw [iInter_memPartitionSet_eq_singleton hsep] at hlimx
  exact (h x).not_ge (ge_of_tendsto' hlimx fun n ↦ mem_iInter.1 hx n)

/-- In a countably separated space, a measurable set of infinite mass for a measure that gives mass
zero to every point contains a decreasing sequence of measurable sets of infinite mass with empty
intersection. -/
theorem exists_antitone_measure_eq_top_of_nullSingletonClass [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [NullSingletonClass μ] {A : Set X} (hA : MeasurableSet A) (htop : μ A = ∞) :
    ∃ E : ℕ → Set X, Antitone E ∧ (∀ n, MeasurableSet (E n) ∧ E n ⊆ A ∧ μ (E n) = ∞) ∧
      ⋂ n, E n = ∅ := by
  classical
  obtain ⟨t, ht, hsep⟩ := exists_seq_separating X MeasurableSet.empty univ
  -- At each step keep a part of infinite mass, on one side of `t n`.
  let D : ℕ → Set X := Nat.rec A fun n D ↦ if μ (D ∩ t n) = ∞ then D ∩ t n else D \ t n
  have hD (n : ℕ) : D (n + 1) = if μ (D n ∩ t n) = ∞ then D n ∩ t n else D n \ t n := rfl
  have hanti : Antitone D := antitone_nat_of_succ_le fun n ↦ by
    rw [hD]
    split_ifs
    · exact inter_subset_left
    · exact sdiff_subset
  have hDm (n : ℕ) : MeasurableSet (D n) ∧ μ (D n) = ∞ := by
    induction n with
    | zero => exact ⟨hA, htop⟩
    | succ n ih =>
      rw [hD]
      split_ifs with h
      · exact ⟨ih.1.inter (ht n), h⟩
      · refine ⟨ih.1.diff (ht n), ?_⟩
        have hadd := measure_inter_add_sdiff (μ := μ) (D n) (ht n)
        rw [ih.2, ENNReal.add_eq_top] at hadd
        exact hadd.resolve_left h
  have hsub : (⋂ n, D n).Subsingleton := fun x hx y hy ↦
    hsep x (mem_univ x) y (mem_univ y) fun n ↦ by
      have hxn := mem_iInter.1 hx (n + 1)
      have hyn := mem_iInter.1 hy (n + 1)
      rw [hD] at hxn hyn
      split_ifs at hxn hyn
      · exact iff_of_true hxn.2 hyn.2
      · exact iff_of_false hxn.2 hyn.2
  have hnull : μ (⋂ n, D n) = 0 := by
    rcases hsub.eq_empty_or_singleton with h | ⟨x, h⟩ <;> simp [h]
  refine ⟨fun n ↦ D n \ ⋂ n, D n, fun m n hmn ↦ sdiff_subset_sdiff_left (hanti hmn),
    fun n ↦ ⟨(hDm n).1.diff (.iInter fun n ↦ (hDm n).1),
      sdiff_subset.trans (hanti n.zero_le), ?_⟩, ?_⟩
  · rw [measure_sdiff_null hnull, (hDm n).2]
  · exact eq_empty_iff_forall_notMem.2 fun x hx ↦
      (mem_iInter.1 hx 0).2 (mem_iInter.2 fun n ↦ (mem_iInter.1 hx n).1)

end MeasureTheory
