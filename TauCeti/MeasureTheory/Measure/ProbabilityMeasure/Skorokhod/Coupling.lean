/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.RealEncoding
import TauCeti.Probability.Quantile

/-!
# Joint-law Skorokhod coupling

Weakly convergent probability laws on a metrizable second-countable space with a standard
Borel structure compatible with its Borel σ-algebra admit a joint law under which the canonical
path coordinates converge almost surely to the limiting canonical coordinate. The proof encodes
the space in the real line using countably many small balls with null boundaries and the Cantor
set, applies the real quantile coupling, and pushes the resulting law forward to sequences in the
original space.

The encoding and quantile arguments are adapted from Igor Kortchemski's
`BGW/Probability/SkorokhodRepresentationEncoding.lean` and
`BGW/Probability/SkorokhodRepresentationReal.lean` in random-trees-lean v1.0.1. The countable
continuity balls replace the measurable partitions used there. For the classical representation
theorem, see Billingsley, *Convergence of Probability Measures*, second edition (1999),
Theorem 6.7, p. 70.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open ProbabilityTheory
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

private theorem ae_tendsto_invFun_quantile {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [Nonempty S]
    (g : S → ℝ) (hg : MeasurableEmbedding g)
    (hreflect : ∀ (u : ℕ → S) (x : S),
      Tendsto (fun n => g (u n)) atTop (𝓝 (g x)) → Tendsto u atTop (𝓝 x))
    (P : ℕ → ProbabilityMeasure S) (Q : ProbabilityMeasure S) {D : Set ℝ} (hD : Dense D)
    (hcdf : ∀ x ∈ D, Tendsto (fun n => cdf ((P n).map g : Measure ℝ) x) atTop
      (𝓝 (cdf (Q.map g : Measure ℝ) x))) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n => hg.invFun (((P n).map g : Measure ℝ).quantile u)) atTop
        (𝓝 (hg.invFun ((Q.map g : Measure ℝ).quantile u))) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hrange (ν : ProbabilityMeasure S) {Z : ℝ → ℝ} (hZ : AEMeasurable Z μ)
      (hZlaw : μ.map Z = (ν.map g : Measure ℝ)) : ∀ᵐ u ∂μ, Z u ∈ Set.range g := by
    apply ae_of_ae_map hZ
    rw [hZlaw, ProbabilityMeasure.toMeasure_map]
    exact ae_map_mem_range hg.measurableSet_range hg.measurable.aemeasurable
  have hq : ∀ᵐ u ∂μ, Tendsto (fun n => ((P n).map g : Measure ℝ).quantile u) atTop
      (𝓝 ((Q.map g : Measure ℝ).quantile u)) :=
    Measure.ae_tendsto_quantile_of_tendsto_cdf volume
      (fun n => ((P n).map g : Measure ℝ)) (Q.map g : Measure ℝ) hD hcdf
  have hUr : ∀ᵐ u ∂μ, ∀ n, ((P n).map g : Measure ℝ).quantile u ∈ Set.range g :=
    ae_all_iff.mpr fun n => hrange (P n) (Measure.measurable_quantile _).aemeasurable
      (Measure.map_quantile_volume_Ioo _)
  have hVr : ∀ᵐ u ∂μ, (Q.map g : Measure ℝ).quantile u ∈ Set.range g :=
    hrange Q (Measure.measurable_quantile _).aemeasurable (Measure.map_quantile_volume_Ioo _)
  filter_upwards [hq, hUr, hVr] with u hu hUu hVu
  have hXeq (n : ℕ) : g (hg.invFun (((P n).map g : Measure ℝ).quantile u)) =
      ((P n).map g : Measure ℝ).quantile u := by
    obtain ⟨x, hx⟩ := hUu n
    rw [← hx, hg.leftInverse_invFun x]
  have hYeq : g (hg.invFun ((Q.map g : Measure ℝ).quantile u)) =
      (Q.map g : Measure ℝ).quantile u := by
    obtain ⟨x, hx⟩ := hVu
    rw [← hx, hg.leftInverse_invFun x]
  apply hreflect
  simpa only [hXeq, hYeq] using hu

/-- **Joint-law Skorokhod coupling.** The canonical coordinates have laws `Q` and `P n`, and the
path coordinates converge to the first coordinate almost everywhere. -/
theorem exists_jointLaw_tendsto_ae_of_tendsto
    {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S]
    [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] [StandardBorelSpace S]
    {P : ℕ → ProbabilityMeasure S} {Q : ProbabilityMeasure S} (h : Tendsto P atTop (𝓝 Q)) :
    ∃ γ : ProbabilityMeasure (S × (ℕ → S)),
      (γ : Measure (S × (ℕ → S))).map Prod.fst = (Q : Measure S) ∧
      (∀ n, (γ : Measure (S × (ℕ → S))).map (fun p ↦ p.2 n) = (P n : Measure S)) ∧
      ∀ᵐ p ∂(γ : Measure (S × (ℕ → S))), Tendsto p.2 atTop (𝓝 p.1) := by
  let := TopologicalSpace.metrizableSpaceMetric S
  let : Nonempty S := Q.nonempty
  obtain ⟨g, hg, hcont, hreflect⟩ :=
    Measure.exists_ae_continuous_real_encoding (Q : Measure S)
  have hlim : Tendsto (fun n => (P n).map g) atTop (𝓝 (Q.map g)) :=
    tendsto_map_of_ae_continuousAt h (fun _ => hg.measurable.aemeasurable) hcont
  obtain ⟨D, hD, hcdf⟩ := exists_dense_tendsto_cdf_of_tendsto hlim
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let U : ℕ → ℝ → ℝ := fun n => ((P n).map g : Measure ℝ).quantile
  let V : ℝ → ℝ := (Q.map g : Measure ℝ).quantile
  let Φ : ℝ → S × (ℕ → S) := fun u => (hg.invFun (V u), fun n => hg.invFun (U n u))
  have hΦ : Measurable Φ := by
    apply Measurable.prodMk (hg.measurable_invFun.comp (Measure.measurable_quantile _))
    apply Measurable.of_eval
    intro n
    exact hg.measurable_invFun.comp (Measure.measurable_quantile _)
  let γ : ProbabilityMeasure (S × (ℕ → S)) :=
    ⟨μ.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance⟩
  have hUlaw (n : ℕ) : μ.map (U n) = Measure.map g (P n : Measure S) := by
    simpa only [U, μ, ProbabilityMeasure.toMeasure_map] using
      (Measure.map_quantile_volume_Ioo ((P n).map g : Measure ℝ))
  have hVlaw : μ.map V = Measure.map g (Q : Measure S) := by
    simpa only [V, μ, ProbabilityMeasure.toMeasure_map] using
      (Measure.map_quantile_volume_Ioo (Q.map g : Measure ℝ))
  have hconv : ∀ᵐ u ∂μ, Tendsto (fun n => hg.invFun (U n u)) atTop
      (𝓝 (hg.invFun (V u))) := by
    simpa only [U, V, μ] using ae_tendsto_invFun_quantile g hg hreflect P Q hD hcdf
  have hγ : (γ : Measure (S × (ℕ → S))) = μ.map Φ := by
    simp only [γ, ProbabilityMeasure.coe_mk]
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [hγ, Measure.map_map measurable_fst hΦ]
    exact MeasurableEmbedding.map_invFun_of_map_eq hg μ Q
      (Measure.measurable_quantile _).aemeasurable hVlaw
  · intro n
    have hn : Measurable (fun p : S × (ℕ → S) => p.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    rw [hγ, Measure.map_map hn hΦ]
    exact MeasurableEmbedding.map_invFun_of_map_eq hg μ (P n)
      (Measure.measurable_quantile _).aemeasurable (hUlaw n)
  · have hmeas : MeasurableSet {p : S × (ℕ → S) | Tendsto p.2 atTop (𝓝 p.1)} :=
      measurableSet_tendsto_fun
        (fun n => (measurable_pi_apply n).comp measurable_snd) measurable_fst
    rw [hγ]
    exact (ae_map_iff hΦ.aemeasurable hmeas).mpr hconv

end MeasureTheory.ProbabilityMeasure
