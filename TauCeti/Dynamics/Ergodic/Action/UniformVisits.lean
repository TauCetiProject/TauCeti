/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Frequent visits to compact families of translates

For a compact set `C`, select a subset with arbitrarily small loss of measure.
For each positive threshold `r`, a compact set `V` makes the fraction of visits
outside `V • C` at most `r` for every selected point and every positive index.
Assume a weak maximal inequality for visits with a finite constant.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology

namespace MeasureTheory

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]
  [TopologicalSpace H] [SigmaCompactSpace H]
  [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [SMul H X]
  [ContinuousSMul H X] {m : Measure H} {F : ℕ → Set H} {D : ℝ≥0∞}
  {μ : Measure X} [IsFiniteMeasure μ] {C : Set X}

section Maximal

variable (hD : D ≠ ∞)
  (hmax : ∀ {A : Set X}, MeasurableSet A → ∀ r : ℝ≥0∞,
    r * μ {x | ∃ n, 0 < n ∧ r * m (F n) < m (F n ∩ (· • x) ⁻¹' A)} ≤ D * μ A)

include hD hmax

private theorem exists_compact_translates (hc : IsCompact C) {r δ : ℝ≥0∞}
    (hr : 0 < r) (hd : 0 < δ) :
    ∃ (V : Set H) (S : Set X), IsCompact V ∧ μ S < δ ∧ ∀ x ∈ C, x ∉ S → ∀ n, 0 < n →
      m (F n ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F n) := by
  let K := compactCovering H
  let A : ℕ → Set X := fun i ↦ (⋃ j, K j • C) \ K i • C
  have hmeas (i) : MeasurableSet (A i) := (MeasurableSet.iUnion
    fun j ↦ ((isCompact_compactCovering H j).smul_set hc).measurableSet).diff
      ((isCompact_compactCovering H i).smul_set hc).measurableSet
  have ha : Antitone A := fun _ _ hij ↦ sdiff_subset_sdiff_right (smul_subset_smul
    (compactCovering_subset H hij) Subset.rfl)
  have he : ⋂ i, A i = ∅ := by
    unfold A
    rw [← Set.sdiff_iUnion, Set.sdiff_self]
  have hsmall : ⨅ i, D * μ (A i) < r * δ := by
    rw [← ENNReal.mul_iInf (fun he ↦ (hD he).elim),
      ← ha.measure_iInter (fun i ↦ (hmeas i).nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩, he, measure_empty, mul_zero]
    exact ENNReal.mul_pos hr.ne' hd.ne'
  obtain ⟨i, hi⟩ := iInf_lt_iff.mp hsmall
  have hb := hmax (hmeas i) r
  refine ⟨K i, _, isCompact_compactCovering H i, lt_of_not_ge (fun hle ↦
    (hb.trans_lt hi).not_ge (mul_le_mul_right hle r)), ?_⟩
  intro x hx hs n hn
  refine le_of_not_gt fun hh ↦ hs ⟨n, hn, hh.trans_le (measure_mono ?_)⟩
  rintro u ⟨hu, hg⟩
  obtain ⟨j, hj⟩ := exists_mem_compactCovering u
  exact ⟨hu, mem_iUnion.mpr ⟨j, smul_mem_smul hj hx⟩, hg⟩

/-- Assume a weak maximal inequality with finite constant for the windows `F n` at
positive indices. For each `ε > 0`, choose `Q ⊆ C` with `μ (C \ Q) < ε`, independently
of `r`. For each `r > 0`, a compact `V` bounds the fraction of each window spent
outside `V • C` by `r` for every point of `Q` and every positive index. -/
theorem exists_uniform_visits_of_maximal_ineq (hc : IsCompact C) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Q ⊆ C, μ (C \ Q) < ε ∧ ∀ r : ℝ≥0∞, 0 < r →
      ∃ V : Set H, IsCompact V ∧ ∀ x ∈ Q, ∀ n, 0 < n →
        m (F n ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F n) := by
  obtain ⟨δ, hd, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  choose V S hv hs he using fun i : ℕ ↦ exists_compact_translates hD hmax hc
    (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top i)) (hd i)
  refine ⟨C \ ⋃ i, S i, sdiff_subset, ?_, fun r hr ↦ ?_⟩
  · rw [Set.sdiff_sdiff_right_self]
    exact (measure_mono inter_subset_right).trans_lt
      ((measure_iUnion_le _).trans_lt ((tsum_le_tsum (fun i ↦ (hs i).le)).trans_lt hsum))
  obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hr.ne'
  refine ⟨V i, hv i, fun x hx n hn ↦ ?_⟩
  exact (he i x hx.1 (fun hx' ↦ hx.2 (mem_iUnion.mpr ⟨i, hx'⟩)) n hn).trans
    (mul_le_mul_left hi.le _)

end Maximal

end MeasureTheory
