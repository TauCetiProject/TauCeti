/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AE
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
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
* `TauCeti.SobolevSection.Represents.of_tendsto`: the pointwise limit of sections representing a
  convergent family of elements represents the limit.
* `TauCeti.FiniteBundleAtlas.ae_iff_forall_ae_restrict_image`: a property holds almost everywhere
  on the manifold exactly when it holds almost everywhere in every chart of the atlas.
-/

public section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

namespace TauCeti

/-- A property of the points of a closed manifold holds almost everywhere exactly when, in every
chart of a finite bundle atlas, it holds at almost every point of the chart image. -/
theorem FiniteBundleAtlas.ae_iff_forall_ae_restrict_image {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] {F : Type*} [NormedAddCommGroup F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    (A : FiniteBundleAtlas E M F V) {P : M → Prop} :
    (∀ᶠ x in Manifold.ae 𝓘(ℝ, E) M, P x) ↔
      ∀ i, ∀ᵐ y ∂μ.restrict (A.image i), P ((A.chart i).symm y) := by
  rw [Manifold.ae_iff_of_iUnion_source_eq_univ (e := fun i ↦ (A.chart i).restr (A.dom i))
    (fun i ↦ restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas _) (A.isOpen_dom i))
    (by simp [(A.isOpen_dom _).interior_eq, inter_eq_right.2 (A.dom_subset_chart_source _),
      A.iUnion_dom]) μ]
  refine forall_congr' fun i ↦ ?_
  rw [ae_restrict_iff' (A.image i).isOpen.measurableSet]
  have htarget (y : E) : y ∈ (((A.chart i).restr (A.dom i)).extend 𝓘(ℝ, E)).target ↔
      y ∈ A.image i := by
    refine Iff.trans ?_ (A.mem_image.trans (Set.ext_iff.1
      ((A.chart i).image_eq_target_inter_inv_preimage (A.dom_subset_chart_source i)) y)).symm
    simp only [mfld_simps, (A.isOpen_dom i).interior_eq]
  refine Filter.eventually_congr (.of_forall fun y ↦ ?_)
  rw [htarget]
  simp only [mfld_simps]
  exact Iff.rfl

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
  rw [A.ae_iff_forall_ae_restrict_image μ]
  refine forall_congr' fun i ↦ ?_
  rw [(hs i).congr_left, Filter.EventuallyEq, ae_restrict_iff' (A.image i).isOpen.measurableSet,
    ae_restrict_iff' (A.image i).isOpen.measurableSet]
  exact Filter.eventually_congr (.of_forall fun y ↦ forall_congr' fun hy ↦
    A.coord_eq_coord_iff hy)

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

/-- **Limits of representatives.** Let `W i` be elements of `W^{k,p}(V)` converging to `w` and
eventually represented by sections `σ i`. If `σ i x` converges to `s x` for almost every `x`, then
`s` represents `w`. -/
theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {W : ι → SobolevSection A μ p k} {σ : ι → ∀ x, V x} (hσ : ∀ᶠ i in l, (W i).Represents (σ i))
    (hW : Tendsto W l (𝓝 w))
    (hs : ∀ᶠ x in Manifold.ae 𝓘(ℝ, E) M, Tendsto (fun i ↦ σ i x) l (𝓝 (s x))) :
    w.Represents s := by
  intro i
  have hL : Tendsto (fun n ↦ A.sectionChartData.chartValueL μ p k i (W n)) l
      (𝓝 (A.sectionChartData.chartValueL μ p k i w)) :=
    ((ContinuousLinearMap.continuous _).tendsto _).comp
      ((continuous_subtypeVal.tendsto _).comp hW)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae'
  have hs' := (A.ae_iff_forall_ae_restrict_image μ).1 hs i
  filter_upwards [hae, ae_all_iff.2 fun m ↦
    Filter.eventually_imp_distrib_left.2 fun h : (W (ns m)).Represents (σ (ns m)) ↦ h i, hs',
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y h₁ h₂ h₃ hy
  rw [A.coord_eq_continuousLinearMapAt (A.dom_subset_baseSet i (A.symm_mem_dom hy))]
  refine tendsto_nhds_unique h₁ (((((A.triv i).continuousLinearMapAt ℝ _).continuous.tendsto
    _).comp (h₃.comp hns)).congr' ?_)
  filter_upwards [hns.eventually hσ] with m hm
  rw [h₂ m hm, A.coord_eq_continuousLinearMapAt (A.dom_subset_baseSet i (A.symm_mem_dom hy))]
  rfl

end SobolevSection.Represents

end TauCeti
