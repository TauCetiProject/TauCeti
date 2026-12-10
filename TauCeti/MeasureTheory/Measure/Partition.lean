/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
import TauCeti.Order.Disjoint

/-!
# Refining measurable partitions

This file collects three tools for refining a partition of a measure space cell by cell.

* `TauCeti.exists_fin_partition_measure_eq`: if every set of a sub-σ-algebra `b` contains sets of
  `b` of every smaller measure, then a set of `b` of measure `(N + 1) δ` splits into `N + 1` sets
  of `b` of measure `δ`, some of which lie in a prescribed subset and cover it up to measure `δ`.
* `TauCeti.cellAlgebra b μ P hP hcover`: for a partition `P` of the space, the σ-algebra of the
  sets of `b` that agree `μ`-almost everywhere with a union of cells of `P`. It is the largest
  sub-σ-algebra of `b` all of whose sets have this form (`TauCeti.le_cellAlgebra_iff`).
* `TauCeti.measure_diff_biUnion_le_sum`: when sets are chosen inside each cell of a finite cover,
  the part of a set `L` that they miss is bounded by the sum of what is missed in each cell.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {b : MeasurableSpace Ω}

/-- **Equal-mass partitions on a divisible measure.** Suppose that every set of a sub-σ-algebra
`b` contains sets of `b` of every smaller measure. Then a set `D ∈ b` of measure `(N + 1) δ`, with
`δ < ∞`, is the disjoint union of `N + 1` sets of `b` of measure `δ`, some of which lie in a
prescribed subset `U ∈ b` of `D` and cover all of `U` except a set of measure at most `δ`. -/
theorem exists_fin_partition_measure_eq (hb : b ≤ m)
    (hdiv : ∀ A, MeasurableSet[b] A → ∀ t ≤ μ A, ∃ B ⊆ A, MeasurableSet[b] B ∧ μ B = t)
    {δ : ℝ≥0∞} (hδ : δ ≠ ∞) (N : ℕ) {D U : Set Ω} (hD : MeasurableSet[b] D)
    (hU : MeasurableSet[b] U) (hUD : U ⊆ D) (hDμ : μ D = (N + 1) * δ) :
    ∃ (Q : Fin (N + 1) → Set Ω) (J : Set (Fin (N + 1))),
      (∀ j, MeasurableSet[b] (Q j) ∧ μ (Q j) = δ) ∧ Pairwise (Disjoint on Q) ∧
        ⋃ j, Q j = D ∧ ⋃ j ∈ J, Q j ⊆ U ∧ μ (U \ ⋃ j ∈ J, Q j) ≤ δ := by
  induction N generalizing D U with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_iff_le_one.2 le_rfl
    refine ⟨fun _ => D, ∅, fun _ => ⟨hD, by simpa using hDμ⟩,
      Subsingleton.pairwise, iUnion_const D, by simp, ?_⟩
    simpa [hDμ] using measure_mono (μ := μ) hUD
  | succ N ih =>
    -- Removing a cell of measure `δ` from `D` leaves a set of measure `(N + 1) δ`.
    have hsub : ∀ {B}, B ⊆ D → MeasurableSet[b] B → μ B = δ → μ (D \ B) = (N + 1) * δ :=
      fun hBD hB hBμ => by
        rw [measure_sdiff hBD (hb _ hB).nullMeasurableSet (hBμ ▸ hδ), hDμ, hBμ]
        exact ENNReal.sub_eq_of_eq_add hδ (by push_cast; ring)
    -- Prepending a cell `B ⊆ D` to a partition of `D \ B` gives a partition of `D`.
    have hcons : ∀ {B} {Q : Fin (N + 1) → Set Ω}, B ⊆ D → Pairwise (Disjoint on Q) →
        ⋃ j, Q j = D \ B → Pairwise (Disjoint on (Fin.cons B Q : Fin (N + 2) → Set Ω)) ∧
          ⋃ j, (Fin.cons B Q : Fin (N + 2) → Set Ω) j = D := fun hBD hQd hQD =>
      ⟨hQd.disjoint_fin_cons fun j => disjoint_sdiff_right.mono_right (hQD ▸ subset_iUnion _ j),
        by rw [iUnion_cons, hQD, union_sdiff_cancel hBD]⟩
    by_cases hδU : δ ≤ μ U
    · -- The first cell lies in `U`.
      obtain ⟨B, hBU, hB, hBμ⟩ := hdiv U hU δ hδU
      obtain ⟨Q, J, hQ, hQd, hQD, hJU, hJμ⟩ := ih (hD.diff hB) (hU.diff hB)
        (sdiff_subset_sdiff_left hUD) (hsub (hBU.trans hUD) hB hBμ)
      obtain ⟨hd, hu⟩ := hcons (hBU.trans hUD) hQd hQD
      have hJ : ⋃ j ∈ insert 0 (Fin.succ '' J), (Fin.cons B Q : Fin (N + 2) → Set Ω) j =
          B ∪ ⋃ j ∈ J, Q j := by
        rw [biUnion_insert, biUnion_image]
        simp only [Fin.cons_zero, Fin.cons_succ]
      refine ⟨Fin.cons B Q, insert 0 (Fin.succ '' J), Fin.cases ⟨hB, hBμ⟩ hQ, hd, hu, ?_, ?_⟩
      · rw [hJ]
        exact union_subset hBU (hJU.trans sdiff_subset)
      · rwa [hJ, ← Set.sdiff_sdiff]
    · -- The first cell lies in `D \ U`, which has measure at least `δ`.
      have hδDU : δ ≤ μ (D \ U) := by
        refine le_trans (ENNReal.le_sub_of_add_le_left (ne_top_of_lt (not_le.1 hδU)) ?_)
          (le_measure_sdiff (μ := μ))
        calc μ U + δ ≤ 1 * δ + 1 * δ := by rw [one_mul]; gcongr; exact (not_le.1 hδU).le
          _ ≤ μ D := by rw [hDμ, ← add_mul]; gcongr; push_cast; exact le_add_self
      obtain ⟨B, hBDU, hB, hBμ⟩ := hdiv (D \ U) (hD.diff hU) δ hδDU
      have hBD : B ⊆ D := hBDU.trans sdiff_subset
      have hUB : U ⊆ D \ B := fun x hx => ⟨hUD hx, fun hxB => (hBDU hxB).2 hx⟩
      obtain ⟨Q, J, hQ, hQd, hQD, hJU, hJμ⟩ := ih (hD.diff hB) hU hUB (hsub hBD hB hBμ)
      obtain ⟨hd, hu⟩ := hcons hBD hQd hQD
      have hJ : ⋃ j ∈ Fin.succ '' J, (Fin.cons B Q : Fin (N + 2) → Set Ω) j = ⋃ j ∈ J, Q j := by
        rw [biUnion_image]
        simp only [Fin.cons_succ]
      exact ⟨Fin.cons B Q, Fin.succ '' J, Fin.cases ⟨hB, hBμ⟩ hQ, hd, hu, hJ ▸ hJU, hJ ▸ hJμ⟩

/-- For a partition `P` of the space, the σ-algebra of the sets of `b` that agree `μ`-almost
everywhere with a union of cells of `P`. Its sets are described by
`TauCeti.measurableSet_cellAlgebra_iff`. -/
@[instance_reducible]
def cellAlgebra (b : MeasurableSpace Ω) (μ : Measure[m] Ω) {ι : Type*} (P : ι → Set Ω)
    (hP : Pairwise (Disjoint on P)) (hcover : ⋃ i, P i = univ) : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[b] s ∧ ∃ I : Set ι, s =ᵐ[μ] ⋃ i ∈ I, P i
  measurableSet_empty := ⟨MeasurableSet.empty, ∅, by simp⟩
  measurableSet_compl s hs := by
    obtain ⟨hs, I, hI⟩ := hs
    exact ⟨hs.compl, Iᶜ,
      biUnion_compl_eq_of_pairwise_disjoint_of_iUnion_eq_univ hcover hP I ▸ hI.compl⟩
  measurableSet_iUnion f hf := by
    choose hf I hI using hf
    refine ⟨MeasurableSet.iUnion hf, ⋃ n, I n, ?_⟩
    rw [biUnion_iUnion]
    exact EventuallyEqSet.countable_iUnion hI

section cellAlgebra

variable {ι : Type*} {P : ι → Set Ω} {hP : Pairwise (Disjoint on P)} {hcover : ⋃ i, P i = univ}

/-- The sets of `cellAlgebra b μ P hP hcover` are the sets of `b` that agree `μ`-almost
everywhere with a union of cells of `P`. -/
@[simp]
theorem measurableSet_cellAlgebra_iff {s : Set Ω} :
    MeasurableSet[cellAlgebra b μ P hP hcover] s ↔
      MeasurableSet[b] s ∧ ∃ I : Set ι, s =ᵐ[μ] ⋃ i ∈ I, P i :=
  Iff.rfl

/-- The cell σ-algebra is contained in `b`. -/
theorem cellAlgebra_le : cellAlgebra b μ P hP hcover ≤ b :=
  fun _ hs => (measurableSet_cellAlgebra_iff.1 hs).1

/-- The cell σ-algebra is the largest sub-σ-algebra of `b` all of whose sets agree `μ`-almost
everywhere with a union of cells of `P`. -/
theorem le_cellAlgebra_iff {c : MeasurableSpace Ω} :
    c ≤ cellAlgebra b μ P hP hcover ↔
      c ≤ b ∧ ∀ s, MeasurableSet[c] s → ∃ I : Set ι, s =ᵐ[μ] ⋃ i ∈ I, P i :=
  ⟨fun h => ⟨h.trans cellAlgebra_le, fun s hs => (measurableSet_cellAlgebra_iff.1 (h s hs)).2⟩,
    fun h s hs => measurableSet_cellAlgebra_iff.2 ⟨h.1 s hs, h.2 s hs⟩⟩

end cellAlgebra

/-- If the cells `D i` cover the space and sets `Q i j`, `j ∈ J i`, are chosen in each cell, the
part of `L` outside all chosen sets has measure at most the sum over the cells `D i` of the
measure of the part of `L ∩ D i` outside the sets chosen for `i`. -/
theorem measure_diff_biUnion_le_sum {κ ι : Type*} [Fintype κ] {D : κ → Set Ω}
    (hD : ⋃ i, D i = univ) (Q : κ → ι → Set Ω) (J : κ → Set ι) (L : Set Ω) :
    μ (L \ ⋃ x ∈ {x : κ × ι | x.2 ∈ J x.1}, Q x.1 x.2) ≤
      ∑ i, μ ((L ∩ D i) \ ⋃ j ∈ J i, Q i j) := by
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
  obtain ⟨hωL, hωS⟩ := hω
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hD.symm ▸ mem_univ ω : ω ∈ ⋃ i, D i)
  refine mem_iUnion.2 ⟨i, ⟨hωL, hi⟩, fun hω => hωS ?_⟩
  obtain ⟨j, hj, hωj⟩ := mem_iUnion₂.1 hω
  exact mem_iUnion₂.2 ⟨(i, j), hj, hωj⟩

end TauCeti
