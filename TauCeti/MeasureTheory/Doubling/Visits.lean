/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Doubling.Maximal

/-!
# Frequent visits to compact families of translates

Let `C` be a compact set. For most points of `C`, almost all of each
averaging set sends the point into `V • C` for some compact `V`.
One set of starting points works for all error thresholds. Only `V`
depends on the threshold.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology

namespace MeasureTheory.DoublingFamily

variable {H X : Type*} [Group H] [MeasurableSpace H] [MeasurableSpace X]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [BorelSpace H]
  [TopologicalSpace.SeparableSpace H]
  [TopologicalSpace X] [T2Space X] [BorelSpace X] [MulAction H X]
  [MeasurableSMul₂ H X] [ContinuousSMul H X]
  {m : Measure H} [m.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
  {F : ℕ → Set H} {D : ℝ≥0∞} (h : DoublingFamily m F D)
  (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure H X μ]
  {C : Set X}

include h

private theorem exists_compact_translates (hc : IsCompact C) {r δ : ℝ≥0∞}
    (hr : 0 < r) (hd : 0 < δ) :
    ∃ (V : Set H) (S : Set X), IsCompact V ∧ μ S < δ ∧ ∀ x ∈ C, x ∉ S → ∀ n, 0 < n →
      m (F n ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F n) := by
  have := (h.compact 1 (by decide)).locallyCompactSpace_of_mem_nhds_of_group (h.nhds 1 (by decide))
  let K := CompactExhaustion.choice H
  let A : ℕ → Set X := fun i ↦ (⋃ j, K j • C) \ K i • C
  have hmeas (i) : MeasurableSet (A i) := (MeasurableSet.iUnion
    fun j ↦ ((K.isCompact j).smul_set hc).measurableSet).diff
      ((K.isCompact i).smul_set hc).measurableSet
  have ha : Antitone A := fun _ _ hij ↦ sdiff_subset_sdiff_right (smul_subset_smul
    (K.subset hij) Subset.rfl)
  have he : ⋂ i, A i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hx 0).1
    exact (mem_iInter.mp hx j).2 hj
  have hsmall : ⨅ i, D * D * μ (A i) < r * δ := by
    rw [← ENNReal.mul_iInf (fun hD ↦ ((ENNReal.mul_ne_top h.finite h.finite) hD).elim),
      ← ha.measure_iInter (fun i ↦ (hmeas i).nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩, he, measure_empty, mul_zero]
    exact ENNReal.mul_pos hr.ne' hd.ne'
  obtain ⟨i, hi⟩ := iInf_lt_iff.mp hsmall
  have hb := h.maximal_bound (μ := μ) (hmeas i) r
  refine ⟨K i, _, K.isCompact i, lt_of_not_ge (fun hle ↦
    (hb.trans_lt hi).not_ge (mul_le_mul_right hle r)), ?_⟩
  intro x hx hs n hn
  refine le_of_not_gt fun hh ↦ hs ⟨n, hn, hh.trans_le (measure_mono ?_)⟩
  rintro u ⟨hu, hg⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (K.iUnion_eq.symm ▸ mem_univ u : u ∈ ⋃ j, K j)
  exact ⟨hu, mem_iUnion.mpr ⟨j, smul_mem_smul hj hx⟩, hg⟩

/-- Uniform recurrence to bounded translates of the original compact
set. The exceptional set in `C` has arbitrarily small measure. -/
theorem exists_uniform_visits (hc : IsCompact C) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Q ⊆ C, μ (C \ Q) < ε ∧ ∀ r : ℝ≥0∞, 0 < r →
      ∃ V : Set H, IsCompact V ∧ ∀ x ∈ Q, ∀ n, 0 < n →
        m (F n ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F n) := by
  obtain ⟨δ, hd, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  choose V S hv hs he using fun i : ℕ ↦ h.exists_compact_translates μ hc
    (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top i)) (hd i)
  refine ⟨C \ ⋃ i, S i, sdiff_subset, ?_, fun r hr ↦ ?_⟩
  · exact (measure_mono (show C \ (C \ ⋃ i, S i) ⊆ ⋃ i, S i by grind)).trans_lt
      ((measure_iUnion_le _).trans_lt ((tsum_le_tsum (fun i ↦ (hs i).le)).trans_lt hsum))
  obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hr.ne'
  refine ⟨V i, hv i, fun x hx n hn ↦ ?_⟩
  exact (he i x hx.1 (fun hx' ↦ hx.2 (mem_iUnion.mpr ⟨i, hx'⟩)) n hn).trans
    (mul_le_mul_left hi.le _)

end MeasureTheory.DoublingFamily
