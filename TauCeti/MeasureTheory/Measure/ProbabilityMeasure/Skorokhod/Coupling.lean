/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.RealEncoding
import TauCeti.Probability.Quantile

/-!
# Joint-law Skorokhod coupling

Weakly convergent probability laws on a metrizable second-countable space with a standard
Borel structure in which open sets are measurable admit a joint law under which the canonical
path coordinates converge almost surely to the limiting canonical coordinate. The proof encodes
the space in the real line using countably many small balls with null boundaries and the Cantor
set, applies the real quantile coupling, and pushes the resulting law forward to sequences in the
original space.

The assembly of the encoded quantile coupling in `ae_tendsto_invFun_quantile` and
`exists_jointLaw_tendsto_ae_of_tendsto`, including decoding through the measurable embedding and
reflection of convergence, is adapted from `BGW.Probability.exists_tendsto_ae_of_tendsto` in
Igor Kortchemski's `BGW/Probability/SkorokhodRepresentation.lean` in random-trees-lean v1.0.1
(commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`). The encoding and quantile arguments are
credited in their own modules. For the classical representation theorem, see Billingsley,
*Convergence of Probability Measures*, second edition (1999), Theorem 6.7, p. 70.
-/

public section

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
  have hright (ν : ProbabilityMeasure S) :
      ∀ᵐ u ∂μ, g (hg.invFun ((ν.map g : Measure ℝ).quantile u)) =
        (ν.map g : Measure ℝ).quantile u := by
    have hright_ae : (fun y : ℝ => g (hg.invFun y)) =ᵐ[(ν.map g : Measure ℝ)] id := by
      have hmap : (ν : Measure S).map g = (ν.map g : Measure ℝ) :=
        (ProbabilityMeasure.toMeasure_map ν (f := g)).symm
      simpa only [MeasurableEmbedding.mod0MeasureIso_toFun,
        MeasurableEmbedding.mod0MeasureIso_invFun] using
        (hg.mod0MeasureIso (μ := (ν : Measure S)) hmap).right_inv_ae
    exact (Measure.measurePreserving_quantile
      (ν.map g : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hright_ae
  have hq : ∀ᵐ u ∂μ, Tendsto (fun n => ((P n).map g : Measure ℝ).quantile u) atTop
      (𝓝 ((Q.map g : Measure ℝ).quantile u)) :=
    Measure.ae_tendsto_quantile_of_tendsto_cdf volume
      (fun n => ((P n).map g : Measure ℝ)) (Q.map g : Measure ℝ) hD hcdf
  have hU : ∀ᵐ u ∂μ, ∀ n, g (hg.invFun (((P n).map g : Measure ℝ).quantile u)) =
      ((P n).map g : Measure ℝ).quantile u :=
    ae_all_iff.mpr fun n => hright (P n)
  have hV : ∀ᵐ u ∂μ, g (hg.invFun ((Q.map g : Measure ℝ).quantile u)) =
      (Q.map g : Measure ℝ).quantile u :=
    hright Q
  filter_upwards [hq, hU, hV] with u hu hUu hVu
  apply hreflect
  simpa only [hUu, hVu] using hu

/-- **Joint-law Skorokhod coupling.** If `P n → Q` weakly, the canonical coordinates have laws
`Q` and `P n`, and the path coordinates converge to the first coordinate almost everywhere. -/
theorem exists_jointLaw_tendsto_ae_of_tendsto
    {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S]
    [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [StandardBorelSpace S]
    {P : ℕ → ProbabilityMeasure S} {Q : ProbabilityMeasure S} (h : Tendsto P atTop (𝓝 Q)) :
    ∃ γ : ProbabilityMeasure (S × (ℕ → S)),
      (γ : Measure (S × (ℕ → S))).map Prod.fst = (Q : Measure S) ∧
      (∀ n, (γ : Measure (S × (ℕ → S))).map (fun p ↦ p.2 n) = (P n : Measure S)) ∧
      ∀ᵐ p ∂(γ : Measure (S × (ℕ → S))), Tendsto p.2 atTop (𝓝 p.1) := by
  let : Nonempty S := Q.nonempty
  obtain ⟨g, hg, hcont, hreflect⟩ :=
    Measure.exists_ae_continuous_real_encoding (Q : Measure S)
  have hlim : Tendsto (fun n => (P n).map g) atTop (𝓝 (Q.map g)) :=
    tendsto_map_of_ae_continuousAt h (fun _ => hg.measurable.aemeasurable) hcont
  obtain ⟨D, hD, hcdf⟩ : ∃ D : Set ℝ, Dense D ∧ ∀ x ∈ D,
      Tendsto (fun n ↦ cdf ((P n).map g : Measure ℝ) x) atTop
        (𝓝 (cdf (Q.map g : Measure ℝ) x)) :=
    ⟨_, dense_setOf_continuousAt_cdf _,
      fun _ hx ↦ tendsto_cdf_of_tendsto_of_continuousAt hlim hx⟩
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let X (ν : ProbabilityMeasure S) : ℝ → S := hg.invFun ∘ (ν.map g : Measure ℝ).quantile
  have hX (ν : ProbabilityMeasure S) : MeasurePreserving (X ν) μ (ν : Measure S) := by
    have hmap : (ν : Measure S).map g = (ν.map g : Measure ℝ) := by
      simp only [ProbabilityMeasure.toMeasure_map]
    simpa only [X, μ, MeasurableEmbedding.mod0MeasureIso_invFun] using
      (hg.mod0MeasureIso hmap).measurePreserving_invFun.comp
        (Measure.measurePreserving_quantile (ν.map g : Measure ℝ))
  let Φ : ℝ → S × (ℕ → S) := fun u ↦ (X Q u, fun n ↦ X (P n) u)
  have hΦ : Measurable Φ :=
    (hX Q).measurable.prodMk (Measurable.of_eval fun n ↦ (hX (P n)).measurable)
  let γ := μ.toProbabilityMeasure.map Φ
  have hconv : ∀ᵐ u ∂μ, Tendsto (fun n => X (P n) u) atTop (𝓝 (X Q u)) := by
    simpa only [X, Function.comp_apply, μ] using
      ae_tendsto_invFun_quantile g hg hreflect P Q hD hcdf
  have hγ : (γ : Measure (S × (ℕ → S))) = μ.map Φ := by
    simp only [γ, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [hγ, Measure.map_map measurable_fst hΦ]
    simpa only [Φ, Function.comp_def] using (hX Q).map_eq
  · intro n
    have hn : Measurable (fun p : S × (ℕ → S) => p.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    rw [hγ, Measure.map_map hn hΦ]
    simpa only [Φ, Function.comp_def] using (hX (P n)).map_eq
  · have hmeas : MeasurableSet {p : S × (ℕ → S) | Tendsto p.2 atTop (𝓝 p.1)} :=
      measurableSet_tendsto_fun
        (fun n => (measurable_pi_apply n).comp measurable_snd) measurable_fst
    rw [hγ]
    exact (ae_map_iff hΦ.aemeasurable hmeas).mpr hconv

end MeasureTheory.ProbabilityMeasure
