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
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Frequent visits to compact families of translates

Let a space `H` act continuously on `X`. Assume a weak maximal inequality for
the sets `F n` in `H`. Given a compact set `C` in `X`, remove an exceptional
set of arbitrarily small measure from `C`. For every remaining point, each
window spends at most a prescribed fraction outside `V • C`. The compact
set `V` depends on that fraction. The exceptional set does not.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Basic Lemma 7.5,
  pp. 372–376. The visit bound gives the uniform estimate for comparing pairs of returns.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal

namespace MeasureTheory

variable {H X ι : Type*} [MeasurableSpace H] [MeasurableSpace X] [SMul H X]
  {m : Measure H} {F : ι → Set H} {D : ℝ≥0∞} {μ : Measure X}

/-- The weak maximal inequality for nonnegative functions gives the same bound for
the measure of visits to a measurable set. -/
theorem measure_maximal_ineq_of_lintegral [MeasurableSMul₂ H X]
    (h : ∀ {f : X → ℝ≥0∞}, Measurable f → ∀ r : ℝ≥0∞,
      r * μ {x | ∃ n, r * m (F n) < ∫⁻ u in F n, f (u • x) ∂m} ≤ D * ∫⁻ x, f x ∂μ)
    {A : Set X} (ha : MeasurableSet A) (r : ℝ≥0∞) :
    r * μ {x | ∃ n, r * m (F n) < m (F n ∩ (· • x) ⁻¹' A)} ≤ D * μ A := by
  have hb := h (measurable_const.indicator ha :
    Measurable (A.indicator (fun _ ↦ (1 : ℝ≥0∞)))) r
  have hi (n : ι) (x : X) :
      (∫⁻ u in F n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u • x) ∂m) =
        m (F n ∩ (· • x) ⁻¹' A) := by
    have hx : MeasurableSet ((fun u : H ↦ u • x) ⁻¹' A) :=
      ha.preimage (measurable_id.smul_const x)
    simp_rw [← Set.indicator_comp_right (fun u : H ↦ u • x)]
    simp only [Function.comp_def]
    rw [lintegral_indicator_const hx, one_mul,
      Measure.restrict_apply hx, inter_comm]
  simpa only [hi, lintegral_indicator_const ha, one_mul] using hb

variable [TopologicalSpace H] [SigmaCompactSpace H]
  [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
  [ContinuousSMul H X] [IsFiniteMeasure μ] {C : Set X}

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

end MeasureTheory
