/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Doubling.Covering
public import TauCeti.MeasureTheory.Group.Foelner.Tempered
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Group.Action.Fiber
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# A maximal inequality for a measure preserving group action

We prove a weak-type maximal inequality for averages over an `IsDoublingFamily` under
a measure-preserving action. The bound is uniform in the index.
For Følner windows, the transfer cost tends to one.
The proof uses the Calderón transference principle.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7,
  Basic Lemma 7.5, pp. 372–376.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology symmDiff

namespace TauCeti.MeasureTheory.IsDoublingFamily

variable {H X : Type*} [Group H] [MeasurableSpace H] [MeasurableSpace X]
  [SMul H X] [IsScalarTower H H X] [MeasurableSMul₂ H X] {m : Measure H}
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [BorelSpace H]
  [SFinite m] [m.IsMulRightInvariant]
  {F : ℕ → Set H} {D : ℝ≥0∞} (h : IsDoublingFamily m F D)

include h

private theorem finite_bound {f : X → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞)
    {N : ℕ} {S : Set X} (hs : MeasurableSet S)
    (hS : ∀ x ∈ S, ∃ n, n ≤ N ∧ r * m (F n) ≤ ∫⁻ u in F n, f (u • x) ∂m)
    {K : Set H} (hk : m K ≠ ∞) (hk0 : 0 < m K) {c : ℝ≥0∞}
    (hc : m ((⋃ k ≤ N, F k) * K) ≤ c * m K) :
    r * μ S ≤ D * c * ∫⁻ x, f x ∂μ := by
  have hp (x : X) : r * m (K ∩ (· • x) ⁻¹' S) ≤
      D * ∫⁻ u in (⋃ k ≤ N, F k) * K, f (u • x) ∂m := by
    apply h.maximal_ineq_translate_of_le (N := N)
    intro u hu
    obtain ⟨n, hle, hme⟩ := hS (u • x) hu.2
    refine ⟨n, hle, ?_, hme.trans_eq ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact mul_mem_mul (mem_iUnion₂.mpr ⟨n, hle, hv⟩) hu.1
    · have act (v : H) : (v * u) • x = v • u • x := smul_assoc v u x
      simpa only [act] using (measurePreserving_mul_right m u).setLIntegral_comp_emb
        (measurableEmbedding_mulRight u) (fun g ↦ f (g • x)) (F n)
  have hm : Measurable fun x : X ↦ ∫⁻ u in (⋃ k ≤ N, F k) * K, f (u • x) ∂m :=
    (hf.comp measurable_smul).lintegral_prod_left'
  have hi := lintegral_mono (μ := μ) hp
  rw [lintegral_const_mul _ (measurable_measure_inter_preimage_smul m hs K),
    lintegral_const_mul _ hm, lintegral_measure_inter_preimage_smul m μ hs K,
    lintegral_setLIntegral_smul hf.aemeasurable] at hi
  apply (ENNReal.mul_le_mul_iff_right hk0.ne' hk).mp
  calc
    m K * (r * μ S) = r * (m K * μ S) := mul_left_comm _ _ _
    _ ≤ D * (m ((⋃ k ≤ N, F k) * K) * ∫⁻ x, f x ∂μ) := hi
    _ ≤ D * (c * m K * ∫⁻ x, f x ∂μ) := by gcongr
    _ = m K * (D * c * ∫⁻ x, f x ∂μ) := by ac_rfl

/-- The weak maximal bound for nonnegative functions. The transfer cost c bounds the
volume ratio for the union of the first N + 1 windows times a test set K.
The set K has positive finite measure and can depend on N. -/
theorem maximal_ineq_of_exists_measure_mul_le (μ : Measure X) [SFinite μ]
    [SMulInvariantMeasure H X μ]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (r : ℝ≥0∞) {c : ℝ≥0∞}
    (hc : ∀ N, ∃ K : Set H, m K ≠ ∞ ∧ 0 < m K ∧ m ((⋃ k ≤ N, F k) * K) ≤ c * m K) :
    r * μ {x | ∃ n, r * m (F n) < ∫⁻ u in F n, f (u • x) ∂m} ≤
      D * c * ∫⁻ x, f x ∂μ := by
  rw [lintegral_congr_ae hf.ae_eq_mk]
  have hle : {x | ∃ n, r * m (F n) < ∫⁻ u in F n, f (u • x) ∂m} ≤ᵐ[μ]
      {x | ∃ n, r * m (F n) < ∫⁻ u in F n, hf.mk f (u • x) ∂m} := by
    filter_upwards [ae_ae_smul_of_ae m
      (.of_forall fun u ↦ (measurePreserving_smul u μ).quasiMeasurePreserving)
      hf.ae_eq_mk] with x hx
    rintro ⟨j, hj⟩
    exact ⟨j, hj.trans_eq (lintegral_congr_ae (ae_restrict_of_ae hx))⟩
  refine le_trans (mul_le_mul_right (measure_mono_ae hle) r) ?_
  rw [ofPred_exists, measure_iUnion_eq_iSup_accumulate, ENNReal.mul_iSup]
  refine iSup_le fun N ↦ ?_
  obtain ⟨K, hk, hk0, hb⟩ := hc N
  refine h.finite_bound hf.measurable_mk r (N := N) ?_ ?_ hk hk0 hb
  · rw [Set.accumulate_def]
    apply MeasurableSet.biUnion (Set.to_countable _)
    intro n _
    exact measurableSet_lt measurable_const
      (hf.measurable_mk.comp measurable_smul).lintegral_prod_left'
  · intro x hx
    obtain ⟨n, hle, hh⟩ := Set.mem_accumulate.mp hx
    exact ⟨n, hle, hh.le⟩

variable [IsFiniteMeasureOnCompacts m]

/-- If the windows satisfy the Følner condition for
compact sets that contain one, the maximal inequality has constant `D`. -/
theorem maximal_ineq_of_tendsto_measure_mul_symmDiff
    (hF : ∀ K : Set H, IsCompact K → 1 ∈ K →
      Tendsto (fun j ↦ m ((K * F j) ∆ F j) / m (F j)) atTop (𝓝 0))
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (F j) < ∫⁻ u in F j, f (u • x) ∂m} ≤
      D * ∫⁻ x, f x ∂μ := by
  have ht : Tendsto (· * (D * ∫⁻ x, f x ∂μ)) (𝓝[>] (1 : ℝ≥0∞)) (𝓝 (1 * (D * ∫⁻ x, f x ∂μ))) :=
    (ENNReal.continuousAt_mul_const (Or.inr one_ne_zero)).mono_left inf_le_left
  rw [one_mul] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [← mul_assoc c D, mul_comm c D]
  refine h.maximal_ineq_of_exists_measure_mul_le μ hf r fun n ↦ ?_
  have hcompact : IsCompact (⋃ k ≤ n, F k) :=
    (finite_Iic n).isCompact_biUnion fun k _ ↦ h.isCompact k
  obtain ⟨j, hj⟩ := (TauCeti.MeasureTheory.eventually_measure_mul_le_of_tendsto
    (hF _ (hcompact.insert 1) (mem_insert _ _)) (show 1 < c from hc)).exists
  exact ⟨_, (h.isCompact j).measure_lt_top.ne, h.measure_pos j,
    (measure_mono (Set.mul_subset_mul (subset_insert _ _) Subset.rfl)).trans hj⟩

/-- A doubling family of Følner windows gives a maximal bound on norms of integrals
when the norm of the function is measurable almost everywhere. -/
theorem maximal_ineq_integral_of_tendsto_measure_mul_symmDiff
    (hF : ∀ K : Set H, IsCompact K → 1 ∈ K →
      Tendsto (fun j ↦ m ((K * F j) ∆ F j) / m (F j)) atTop (𝓝 0))
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (F j) < ‖∫ u in F j, f (u • x) ∂m‖ₑ} ≤
      D * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  refine le_trans ?_ (h.maximal_ineq_of_tendsto_measure_mul_symmDiff hF μ hf r)
  gcongr r * ?_
  exact measure_mono (setOf_exists_lt_eNorm_integral_subset
    (fun j ↦ m.restrict (F j)) (fun j ↦ r * m (F j)) (fun _ x u ↦ f (u • x)))

end TauCeti.MeasureTheory.IsDoublingFamily
