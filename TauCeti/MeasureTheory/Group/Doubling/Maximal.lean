/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Doubling.Covering
public import TauCeti.MeasureTheory.Group.Foelner.Tempered
public import Mathlib.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.Action.Fiber

/-!
# A maximal inequality for a measure preserving group action

We prove a weak-type maximal inequality for averages over a `DoublingFamily` under
a measure-preserving action. The bound is uniform in the index.
The transfer cost depends on the choice of the test window.
The proof uses the Calderón transference principle.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7,
  Basic Lemma 7.5, pp. 372–376.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology symmDiff

namespace MeasureTheory.DoublingFamily

variable {H X : Type*} [Group H] [MeasurableSpace H] [MeasurableSpace X]
  [MulAction H X] [MeasurableSMul₂ H X] {m : Measure H}
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [BorelSpace H]
  [SigmaCompactSpace H] [m.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts m]
  {F : ℕ → Set H} {D : ℝ≥0∞} (h : DoublingFamily m F D)

include h

private theorem finite_bound {f : X → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞)
    {N : ℕ} {S : Set X} (hs : MeasurableSet S)
    (hS : ∀ x ∈ S, ∃ n, n ≤ N ∧ r * m (F n) ≤ ∫⁻ u in F n, f (u • x) ∂m)
    {K : Set H} (hk : IsCompact K) (hk0 : 0 < m K) {c : ℝ≥0∞}
    (hc : m (F N * K) ≤ c * m K) :
    r * μ S ≤ D * c * ∫⁻ x, f x ∂μ := by
  have := h.locallyCompactSpace
  have hp (x : X) : r * m (K ∩ (· • x) ⁻¹' S) ≤
      D * ∫⁻ u in F N * K, f (u • x) ∂m := by
    apply h.maximal_ineq_translate_of_le (N := N)
    intro u hu
    obtain ⟨n, hle, hme⟩ := hS (u • x) hu.2
    refine ⟨n, hle, ?_, hme.trans_eq ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact mul_mem_mul (h.mono hle hv) hu.1
    · simpa only [mul_smul] using (measurePreserving_mul_right m u).setLIntegral_comp_emb
        (measurableEmbedding_mulRight u) (fun g ↦ f (g • x)) (F n)
  have hm : Measurable fun x : X ↦ ∫⁻ u in F N * K, f (u • x) ∂m :=
    (hf.comp measurable_smul).lintegral_prod_left'
  have hi := lintegral_mono (μ := μ) hp
  rw [lintegral_const_mul _ (measurable_measure_inter_preimage_smul m hs hk.measurableSet),
    lintegral_const_mul _ hm, lintegral_measure_inter_preimage_smul m μ hs hk.measurableSet,
    lintegral_setLIntegral_smul hf] at hi
  apply (ENNReal.mul_le_mul_iff_right hk0.ne' hk.measure_lt_top.ne).mp
  calc
    m K * (r * μ S) = r * (m K * μ S) := mul_left_comm _ _ _
    _ ≤ D * (m (F N * K) * ∫⁻ x, f x ∂μ) := hi
    _ ≤ D * (c * m K * ∫⁻ x, f x ∂μ) := by gcongr
    _ = m K * (D * c * ∫⁻ x, f x ∂μ) := by ac_rfl

/-- The weak maximal bound for nonnegative functions. The transfer cost c bounds the
volume ratio for a compact test set K that can depend on the last index N. -/
theorem maximal_ineq_lintegral (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞) {c : ℝ≥0∞}
    (hc : ∀ N, ∃ K : Set H, IsCompact K ∧ 0 < m K ∧ m (F N * K) ≤ c * m K) :
    r * μ {x | ∃ n, r * m (F n) < ∫⁻ u in F n, f (u • x) ∂m} ≤
      D * c * ∫⁻ x, f x ∂μ := by
  have := h.locallyCompactSpace
  rw [ofPred_exists, measure_iUnion_eq_iSup_accumulate, ENNReal.mul_iSup]
  refine iSup_le fun N ↦ ?_
  obtain ⟨K, hk, hk0, hb⟩ := hc N
  refine h.finite_bound hf r (N := N) ?_ ?_ hk hk0 hb
  · rw [Set.accumulate_def]
    apply MeasurableSet.biUnion (Set.to_countable _)
    intro n _
    exact measurableSet_lt measurable_const (hf.comp measurable_smul).lintegral_prod_left'
  · intro x hx
    obtain ⟨n, hle, hh⟩ := Set.mem_accumulate.mp hx
    exact ⟨n, hle, hh.le⟩

/-- For a doubling family, a compact test window of positive volume whose
thickening at most doubles its volume gives maximal constant `2 * D`.
The test window may depend on the compact thickening set. -/
theorem maximal_ineq_of_foelner
    (hF : ∀ K : Set H, IsCompact K → 1 ∈ K →
      ∃ L : Set H, IsCompact L ∧ 0 < m L ∧ m (K * L) ≤ 2 * m L)
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (F j) < ∫⁻ u in F j, f (u • x) ∂m} ≤
      2 * D * ∫⁻ x, f x ∂μ := by
  rw [mul_comm 2 D]
  exact h.maximal_ineq_lintegral μ hf r fun j ↦
    hF _ (h.compact j) (mem_of_mem_nhds (h.nhds j))

end MeasureTheory.DoublingFamily

namespace TauCeti.MeasureTheory.IsTemperedFoelner

variable {H X : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H] [SigmaCompactSpace H]
  [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X]
  {m : Measure H} [m.IsMulRightInvariant]

variable {F : ℕ → Set H} {C : ℝ≥0∞}
variable [IsFiniteMeasureOnCompacts m]

/-- For tempered Følner windows with doubling constant D, the maximal bound has
constant 2D. -/
theorem maximal_ineq_of_doubling (h : IsTemperedFoelner m F C) {D : ℝ≥0∞}
    (hd : DoublingFamily m F D)
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (F j) < ∫⁻ u in F j, f (u • x) ∂m} ≤
      2 * D * ∫⁻ x, f x ∂μ := by
  refine hd.maximal_ineq_of_foelner ?_ μ hf r
  intro K hk h1
  obtain ⟨j, hj⟩ := h.exists_measure_mul_le_two hk h1
  exact ⟨_, h.isCompact j, h.measure_pos j, hj⟩

end TauCeti.MeasureTheory.IsTemperedFoelner
