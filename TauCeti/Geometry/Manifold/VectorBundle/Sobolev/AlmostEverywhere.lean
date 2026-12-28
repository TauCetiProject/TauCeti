/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AE
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
import TauCeti.Geometry.Manifold.Measure.Atlas

/-!
# Sections representing the same Sobolev section agree almost everywhere

An element of `W^{k,p}(V)` over a closed manifold is a class of sections, given by its readings in
the charts of a finite bundle atlas. This file shows that these are classes for equality almost
everywhere on the manifold, in the sense of `TauCeti.Manifold.ae`, which does not refer to the
atlas or to a measure.

## Main results

* `TauCeti.SobolevSection.Represents.represents_iff_ae_eq`: the representatives of an element are
  the sections almost everywhere equal to one of them.
* `TauCeti.SobolevSection.Represents.eq_iff_ae_eq`, `TauCeti.SobolevSection.Represents.eq_zero_iff`:
  two elements are equal exactly when their representatives agree almost everywhere, and an element
  is zero exactly when its representative vanishes almost everywhere.
* `TauCeti.SobolevSection.Represents.of_tendsto`: a pointwise limit of representatives represents
  the limit in `W^{k,p}(V)`.
-/

public section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

namespace TauCeti

namespace SobolevSection.Represents

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
  {w w' : SobolevSection A μ p k} {s t : ∀ x, V x}

/-- The sections representing an element of `W^{k,p}(V)` are those which agree almost everywhere
with one of them. -/
theorem represents_iff_ae_eq (hs : w.Represents s) :
    w.Represents t ↔ ∀ᶠ x in Manifold.ae 𝓘(ℝ, E) M, s x = t x := by
  rw [Manifold.ae_iff_of_iUnion_source_eq_univ (e := fun i ↦ (A.chart i).restr (A.dom i))
    (fun i ↦ restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas _) (A.isOpen_dom i))
    (by simp [(A.isOpen_dom _).interior_eq, inter_eq_right.2 (A.dom_subset_chart_source _),
      A.iUnion_dom]) μ]
  refine forall_congr' fun i ↦ ?_
  rw [(hs i).congr_left, Filter.EventuallyEq, ae_restrict_iff' (A.image i).isOpen.measurableSet]
  have htarget (y : E) : y ∈ (((A.chart i).restr (A.dom i)).extend 𝓘(ℝ, E)).target ↔
      y ∈ A.image i := by
    refine Iff.trans ?_ (A.mem_image.trans (Set.ext_iff.1
      ((A.chart i).image_eq_target_inter_inv_preimage (A.dom_subset_chart_source i)) y)).symm
    simp only [mfld_simps, (A.isOpen_dom i).interior_eq]
  refine Filter.eventually_congr (.of_forall fun y ↦ ?_)
  rw [htarget]
  refine forall_congr' fun hy ↦ (A.coord_eq_coord_iff hy).trans ?_
  simp only [mfld_simps]

/-- Two elements of `W^{k,p}(V)` are equal exactly when sections representing them agree almost
everywhere. -/
theorem eq_iff_ae_eq (hs : w.Represents s) (ht : w'.Represents t) :
    w = w' ↔ ∀ᶠ x in Manifold.ae 𝓘(ℝ, E) M, s x = t x := by
  rw [← hs.represents_iff_ae_eq]
  exact ⟨fun h ↦ h ▸ ht, fun h ↦ eq_of_ae_eq_coord h ht⟩

/-- An element of `W^{k,p}(V)` is zero exactly when a section representing it vanishes almost
everywhere. -/
theorem eq_zero_iff (hs : w.Represents s) :
    w = 0 ↔ ∀ᶠ x in Manifold.ae 𝓘(ℝ, E) M, s x = 0 :=
  hs.eq_iff_ae_eq fun i ↦ (A.sectionChartData.chartValueL_zero_ae_coord i).trans
    (A.sectionChartData_coord_ae_eq μ i 0)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- **Limits of representatives.** If `w a → w₀` in `W^{k,p}(V)` along a countably generated filter,
if `s a` represents `w a`, and if `s a` converges to `s₀` pointwise, then `s₀` represents `w₀`. -/
theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {w : ι → SobolevSection A μ p k} {w₀ : SobolevSection A μ p k} {s : ι → ∀ x, V x}
    {s₀ : ∀ x, V x} (hs : ∀ᶠ a in l, (w a).Represents (s a)) (hw : Tendsto w l (𝓝 w₀))
    (h : ∀ x, Tendsto (fun a ↦ s a x) l (𝓝 (s₀ x))) : w₀.Represents s₀ := by
  obtain ⟨a, ha⟩ := l.exists_seq_tendsto
  obtain ⟨m, hm⟩ := eventually_atTop.1 (ha.eventually hs)
  intro i
  -- Along a sequence the chart data converge almost everywhere.
  have hval : Tendsto (fun n ↦ A.sectionChartData.chartValueL μ p k i (w (a n))) atTop
      (𝓝 (A.sectionChartData.chartValueL μ p k i w₀)) :=
    ((A.sectionChartData.chartValueL μ p k i).continuous.comp
      continuous_subtypeVal).continuousAt.tendsto.comp (hw.comp ha)
  obtain ⟨ns, hns_mono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun n : {n // m ≤ ns n} ↦ hm (ns n) n.property i,
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hn hyi
  have hb := A.image_subset_target_inter_preimage_baseSet i hyi
  refine tendsto_nhds_unique hy (Tendsto.congr' (f₁ := fun n ↦ A.coord i (s (a (ns n))) y) ?_ ?_)
  · filter_upwards [hns_mono.tendsto_atTop.eventually_ge_atTop m] with n hnm
    exact (hn ⟨n, hnm⟩).symm
  · simp only [A.coord_eq_continuousLinearMapAt hb.2]
    exact ((A.triv i).continuousLinearMapAt ℝ _).continuous.continuousAt.tendsto.comp
      ((h _).comp (ha.comp hns_mono.tendsto_atTop))

end SobolevSection.Represents

end TauCeti
