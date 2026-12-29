/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AE
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Measure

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
* `TauCeti.SobolevSection.Represents.of_tendsto`,
  `TauCeti.SobolevSection.Represents.of_tendsto_ae`: a pointwise, or almost everywhere, limit of
  representatives represents the limit in `W^{k,p}(V)`.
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

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- Limits of representatives, for convergence at almost every point of every chart image. -/
private theorem of_tendsto_of_forall_ae_image {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {W : ι → SobolevSection A μ p k} {σ : ι → ∀ x, V x}
    (hσ : ∀ᶠ a in l, (W a).Represents (σ a)) (hW : Tendsto W l (𝓝 w))
    (h : ∀ i, ∀ᵐ y ∂μ.restrict (A.image i), Tendsto (fun a ↦ σ a ((A.chart i).symm y)) l
      (𝓝 (s ((A.chart i).symm y)))) : w.Represents s := by
  intro i
  have hL : Tendsto (fun a ↦ A.sectionChartData.chartValueL μ p k i (W a)) l
      (𝓝 (A.sectionChartData.chartValueL μ p k i w)) :=
    ((ContinuousLinearMap.continuous _).tendsto _).comp
      ((continuous_subtypeVal.tendsto _).comp hW)
  obtain ⟨ns, hns, hae⟩ := ((tendstoInMeasure_of_tendsto_Lp hL).congr'
    (hσ.mono fun _ h ↦ h i) .rfl).exists_seq_tendsto_ae'
  filter_upwards [hae, h i, ae_restrict_mem (A.image i).isOpen.measurableSet] with y h₁ h₂ hy
  simp only [A.coord_eq_continuousLinearMapAt (A.dom_subset_baseSet i (A.symm_mem_dom hy))] at h₁ ⊢
  exact tendsto_nhds_unique h₁
    ((((A.triv i).continuousLinearMapAt ℝ _).continuous.tendsto _).comp (h₂.comp hns))

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- **Limits of representatives.** If `w a → w₀` in `W^{k,p}(V)` along a countably generated filter,
if `s a` represents `w a`, and if `s a` converges to `s₀` pointwise, then `s₀` represents `w₀`. -/
theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {w : ι → SobolevSection A μ p k} {w₀ : SobolevSection A μ p k} {s : ι → ∀ x, V x}
    {s₀ : ∀ x, V x} (hs : ∀ᶠ a in l, (w a).Represents (s a)) (hw : Tendsto w l (𝓝 w₀))
    (h : ∀ x, Tendsto (fun a ↦ s a x) l (𝓝 (s₀ x))) : w₀.Represents s₀ :=
  of_tendsto_of_forall_ae_image hs hw fun _ ↦ .of_forall fun _ ↦ h _

/-- **Almost everywhere limits of representatives.** Let `W i` be elements of `W^{k,p}(V)`
converging to `w` along a nontrivial countably generated filter and eventually represented by
sections `σ i`. If `σ i x` converges to `s x` along this filter for almost every `x`, then `s`
represents `w`. -/
theorem of_tendsto_ae {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {W : ι → SobolevSection A μ p k} {σ : ι → ∀ x, V x} (hσ : ∀ᶠ i in l, (W i).Represents (σ i))
    (hW : Tendsto W l (𝓝 w))
    (hs : ∀ᶠ x in Manifold.ae 𝓘(ℝ, E) M, Tendsto (fun i ↦ σ i x) l (𝓝 (s x))) :
    w.Represents s :=
  of_tendsto_of_forall_ae_image hσ hW ((A.ae_iff_forall_ae_restrict_image μ).1 hs)

end SobolevSection.Represents

end TauCeti
