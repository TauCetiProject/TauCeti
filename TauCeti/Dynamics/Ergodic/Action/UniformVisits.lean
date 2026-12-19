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
public import TauCeti.MeasureTheory.Group.Doubling.Maximal

/-!
# Frequent visits to compact families of translates

For a compact set `C`, select a subset with arbitrarily small loss of measure.
For each positive threshold `r`, a compact set `V` makes the fraction of visits
outside `V • C` at most `r` for every selected point and every window.
The general result assumes a weak maximal inequality for an arbitrary family of windows.
For a doubling family, the maximal inequality applies to the positive indices.
This return estimate lets us compare nearby trajectories in Basic Lemma 7.5 even
when the length of the window depends on the pair of starting points.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7,
  Basic Lemma 7.5, pp. 372–376.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology

namespace MeasureTheory

section Maximal

variable {H X ι : Type*} [MeasurableSpace H] [MeasurableSpace X]
  [TopologicalSpace H] [SigmaCompactSpace H]
  [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [SMul H X]
  [ContinuousSMul H X] {m : Measure H} {F : ι → Set H} {D : ℝ≥0∞}
  {μ : Measure X} [IsFiniteMeasure μ] {C : Set X}

variable (hD : D ≠ ∞)
  (hmax : ∀ {A : Set X}, MeasurableSet A → ∀ r : ℝ≥0∞,
    r * μ {x | ∃ n, r * m (F n) < m (F n ∩ (· • x) ⁻¹' A)} ≤ D * μ A)

include hD hmax

private theorem exists_compact_translates (hc : IsCompact C) {r δ : ℝ≥0∞}
    (hr : 0 < r) (hd : 0 < δ) :
    ∃ (V : Set H) (S : Set X), IsCompact V ∧ μ S < δ ∧ ∀ x ∈ C, x ∉ S → ∀ n,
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
  let S := {x | ∃ n, r * m (F n) < m (F n ∩ (· • x) ⁻¹' A i)}
  have hS : μ S < δ := by
    by_contra! hle
    exact (hb.trans_lt hi).not_ge (mul_le_mul_right hle r)
  refine ⟨K i, S, isCompact_compactCovering H i, hS, ?_⟩
  intro x hx hs n
  refine le_of_not_gt fun hh ↦ hs ⟨n, hh.trans_le (measure_mono ?_)⟩
  rintro u ⟨hu, hg⟩
  obtain ⟨j, hj⟩ := exists_mem_compactCovering u
  exact ⟨hu, mem_iUnion.mpr ⟨j, smul_mem_smul hj hx⟩, hg⟩

/-- Assume a weak maximal inequality with finite constant for the windows `F n`.
For each `ε > 0`, choose `Q ⊆ C` with `μ (C \ Q) < ε`, independently
of `r`. For each `r > 0`, a compact `V` bounds the fraction of each window spent
outside `V • C` by `r` for every point of `Q` and every index. -/
theorem exists_uniform_visits_of_maximal_ineq (hc : IsCompact C) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Q ⊆ C, μ (C \ Q) < ε ∧ ∀ r : ℝ≥0∞, 0 < r →
      ∃ V : Set H, IsCompact V ∧ ∀ x ∈ Q, ∀ n,
        m (F n ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F n) := by
  obtain ⟨δ, hd, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  choose V S hv hs he using fun i : ℕ ↦ exists_compact_translates hD hmax hc
    (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top i)) (hd i)
  refine ⟨C \ ⋃ i, S i, sdiff_subset, ?_, fun r hr ↦ ?_⟩
  · rw [Set.sdiff_sdiff_right_self]
    exact (measure_mono inter_subset_right).trans_lt
      ((measure_iUnion_le _).trans_lt ((tsum_le_tsum (fun i ↦ (hs i).le)).trans_lt hsum))
  obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hr.ne'
  refine ⟨V i, hv i, fun x hx n ↦ ?_⟩
  exact (he i x hx.1 (fun hx' ↦ hx.2 (mem_iUnion.mpr ⟨i, hx'⟩)) n).trans
    (mul_le_mul_left hi.le _)

end Maximal

section Doubling

variable {H X : Type*} [Group H] [MeasurableSpace H] [MeasurableSpace X]
  [TopologicalSpace H] [SigmaCompactSpace H]
  [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [MulAction H X]
  [ContinuousSMul H X] {m : Measure H} {F : ℕ → Set H} {D : ℝ≥0∞}
  {μ : Measure X} [IsFiniteMeasure μ] {C : Set X}

namespace DoublingFamily

variable [IsTopologicalGroup H] [T2Space H] [BorelSpace H] [MeasurableSMul₂ H X]
  [m.IsMulRightInvariant] [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
  (h : DoublingFamily m F D) (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure H X μ]

include h

/-- For a doubling family, choose a subset of the compact set `C` with loss of measure
below `ε`. For each `r > 0`, the subset has a uniform bound `r` on the fraction of
each positive window spent outside the compact family of translates `V • C`. -/
theorem exists_uniform_visits (hc : IsCompact C) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Q ⊆ C, μ (C \ Q) < ε ∧ ∀ r : ℝ≥0∞, 0 < r →
      ∃ V : Set H, IsCompact V ∧ ∀ x ∈ Q, ∀ n, 0 < n →
        m (F n ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F n) := by
  let W : {n : ℕ // 0 < n} → Set H := fun i ↦ F i.val
  have hm {A : Set X} (ha : MeasurableSet A) (r : ℝ≥0∞) :
      r * μ {x | ∃ i, r * m (W i) < m (W i ∩ (· • x) ⁻¹' A)} ≤ D * D * μ A := by
    simpa only [W, Subtype.exists, exists_prop] using h.maximal_ineq (μ := μ) ha r
  obtain ⟨Q, hQ, hl, hV⟩ := exists_uniform_visits_of_maximal_ineq
    (ENNReal.mul_ne_top h.finite h.finite) hm hc hε
  refine ⟨Q, hQ, hl, fun r hr ↦ ?_⟩
  obtain ⟨V, hv, he⟩ := hV r hr
  exact ⟨V, hv, fun x hx n hn ↦ he x hx ⟨n, hn⟩⟩

end DoublingFamily

end Doubling

end MeasureTheory
