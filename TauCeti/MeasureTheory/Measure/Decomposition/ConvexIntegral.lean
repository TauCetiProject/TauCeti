/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.Semicontinuity.Defs
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Constructions.BorelSpace.Semicontinuous
import TauCeti.MeasureTheory.Function.ConditionalLExpectation.Jensen
import TauCeti.Probability.Martingale.Convergence.CondLExp

/-!
# Integrals of convex functions of a density

Let `μ ≪ ν` with `μ` s-finite, and let `φ : ℝ≥0∞ → ℝ≥0∞` be convex and lower semicontinuous on a
closed set which contains the values of the density `dμ/dν`. This file studies the integral
`∫⁻ φ (dμ/dν) dν` when the two measures are observed through a measurable map or restricted to a
sub-σ-algebra.

* *Data processing*: the integral does not increase, if the image or the restriction of `ν` is
  σ-finite. The new density is the conditional expectation of `dμ/dν`, so this is the conditional
  Jensen inequality.
* *Approximation*, for `μ` finite: along a filtration on whose levels `ν` is σ-finite, the integrals
  for the restrictions converge to the integral for the restrictions to the supremum of the
  filtration. Similarly, for maps whose σ-algebras increase to a σ-algebra for which `dμ/dν` is
  `ν`-almost everywhere equal to a measurable function, and for which the images of `ν` are
  σ-finite, the integrals for the images converge to `∫⁻ φ (dμ/dν) dν`. If `ν` is finite, there is
  one filtration of finite σ-algebras, depending on `μ` and `ν` only, along which the integrals for
  the restrictions converge to `∫⁻ φ (dμ/dν) dν` for every `φ`. In particular this integral is the
  supremum of its values on finite σ-algebras.

No hypothesis is made on the measurable spaces, and all values may be infinite. The case of two
arbitrary finite measures `μ` and `ν` is covered by taking `μ + ν` as the second measure: the
`f`-divergence of `μ` and `ν` is `∫⁻ φ (dμ/d(μ + ν)) d(μ + ν)` for a function `φ` which is convex
on `[0, 1]`, and `dμ/d(μ + ν) ≤ 1`.

For a real-valued convex function `f` with `f (dμ/dν)` integrable, data processing for a map is
`ConvexOn.integral_comp_rnDeriv_map_le`, about Bochner integrals.

## Main results

* `TauCeti.MeasureTheory.lintegral_comp_rnDeriv_map_eq`,
  `TauCeti.MeasureTheory.lintegral_comp_rnDeriv_trim_eq`: the integrals for the images and the
  restrictions, in terms of a conditional expectation of `dμ/dν`, for any measurable `φ`.
* `ConvexOn.lintegral_comp_rnDeriv_map_le`, `ConvexOn.lintegral_comp_rnDeriv_trim_le`: data
  processing.
* `ConvexOn.tendsto_lintegral_comp_rnDeriv_trim`, `ConvexOn.tendsto_lintegral_comp_rnDeriv_map`:
  convergence along a filtration, and along maps which determine the density in the limit.
* `TauCeti.MeasureTheory.exists_filtration_finite_tendsto_lintegral_comp_rnDeriv_trim`: one
  filtration of finite σ-algebras for all convex functions.
* `ConvexOn.lintegral_comp_rnDeriv_eq_iSup_trim`: the integral is the supremum of its values on
  finite sub-σ-algebras.

## Provenance

The results are adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, where they are proved for `f`-divergences:
file `Statlib/Divergence/FDiv/Trim.lean`, Copyright (c) 2024 Rémy Degenne, by Rémy Degenne,
declarations `fDiv_map_eq_lintegral_mixtureFun_condLExp`, `fDiv_map_le`, `fDiv_trim_le`, and file
`Statlib/Divergence/FDiv/TrimApprox.lean`, Copyright (c) 2026 Rémy Degenne, by Rémy Degenne,
declarations `tendsto_fDiv_trim_iSup`, `exists_tendsto_fDiv_trim`, `fDiv_eq_iSup_fDiv_trim`. The
first of these files is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

variable {X Y : Type*} {m mX : MeasurableSpace X} {mY : MeasurableSpace Y} {μ ν : Measure X}
  {s : Set ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞}

namespace TauCeti.MeasureTheory

/-- Let `μ ≪ ν` with `μ` s-finite, and let `g` be a measurable map for which the image of `ν` is
σ-finite. The integral of a function `φ` of the density of the images of `μ` and `ν` by `g` is the
integral of `φ` of the conditional expectation of `dμ/dν` given `g`. The function `φ` only has to be
almost everywhere measurable for the image of `ν` by this conditional expectation. -/
theorem lintegral_comp_rnDeriv_map_eq [SFinite μ] (hμν : μ ≪ ν) {g : X → Y} (hg : Measurable g)
    [hσ : SigmaFinite (ν.map g)] (hφ : AEMeasurable φ (ν.map (ν⁻[μ.rnDeriv ν | mY.comap g]))) :
    ∫⁻ y, φ ((μ.map g).rnDeriv (ν.map g) y) ∂ν.map g =
      ∫⁻ x, φ (ν⁻[μ.rnDeriv ν | mY.comap g] x) ∂ν := by
  have : SigmaFinite (ν.trim hg.comap_le) :=
    ((hg.measurePreserving ν).sigmaFinite_trim_comap_iff_sigmaFinite_trim le_rfl).2
      (by rwa [trim_eq_self])
  have : SigmaFinite ν := .of_map _ hg.aemeasurable hσ
  have hmeas := Measure.measurable_rnDeriv (μ.map g) (ν.map g)
  -- This is Mathlib's `rnDeriv_map`, which assumes that `μ` is finite.
  have hae : (μ.map g).rnDeriv (ν.map g) ∘ g =ᵐ[ν] ν⁻[μ.rnDeriv ν | mY.comap g] := by
    refine ae_eq_condLExp hg.comap_le ν _ (hmeas.comp (comap_measurable g)) ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Function.comp_apply]
    rw [← setLIntegral_map ht hmeas hg, Measure.setLIntegral_rnDeriv' (hμν.map hg) ht,
      Measure.setLIntegral_rnDeriv' hμν (hg ht), Measure.map_apply hg ht]
  rw [← Measure.map_congr hae, ← Measure.map_map hmeas hg] at hφ
  refine (lintegral_map' (hφ.comp_aemeasurable hmeas.aemeasurable) hg.aemeasurable).trans
    (lintegral_congr_ae ?_)
  filter_upwards [hae] with x hx
  exact congrArg φ hx

/-- Let `μ ≪ ν` with `μ` s-finite, and let `m` be a sub-σ-algebra on which `ν` is σ-finite. The
integral of a function `φ` of the density of the restrictions of `μ` and `ν` to `m` is the integral
of `φ` of the conditional expectation of `dμ/dν` given `m`. The function `φ` only has to be almost
everywhere measurable for the image of `ν` by this conditional expectation. -/
theorem lintegral_comp_rnDeriv_trim_eq [SFinite μ] (hμν : μ ≪ ν) (hm : m ≤ mX)
    [hσ : SigmaFinite (ν.trim hm)] (hφ : AEMeasurable φ (ν.map (ν⁻[μ.rnDeriv ν | m]))) :
    ∫⁻ x, φ ((μ.trim hm).rnDeriv (ν.trim hm) x) ∂ν.trim hm =
      ∫⁻ x, φ (ν⁻[μ.rnDeriv ν | m] x) ∂ν := by
  rw [trim_eq_map] at hσ
  simp_rw [trim_eq_map]
  rw [lintegral_comp_rnDeriv_map_eq hμν (measurable_id'' hm) (by rwa [MeasurableSpace.comap_id]),
    MeasurableSpace.comap_id]

end TauCeti.MeasureTheory

open TauCeti.MeasureTheory

namespace ConvexOn

/-- The measurability assumed by `TauCeti.MeasureTheory.lintegral_comp_rnDeriv_map_eq`, for a
convex lower semicontinuous function on a closed set containing the values of the density. -/
private lemma aemeasurable_map_condLExp_rnDeriv (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) (hm : m ≤ mX) [SigmaFinite (ν.trim hm)]
    (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) : AEMeasurable φ (ν.map (ν⁻[μ.rnDeriv ν | m])) :=
  hlsc.aemeasurable_map hs.measurableSet (measurable_condLExp' _ _ _).aemeasurable
    (hφ.1.condLExp_mem hs hm hd)

/-- **Data processing for a measurable map.** Let `μ ≪ ν` with `μ` s-finite, and let `g` be a
measurable map for which the image of `ν` is σ-finite. Let `φ` be convex and lower semicontinuous on
a closed set containing the values of `dμ/dν`. The integral of `φ` of the density of `μ` with
respect to `ν` does not increase when both measures are replaced by their images by `g`. -/
theorem lintegral_comp_rnDeriv_map_le [SFinite μ] (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) (hμν : μ ≪ ν) {g : X → Y}
    (hg : Measurable g) [SigmaFinite (ν.map g)] (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) :
    ∫⁻ y, φ ((μ.map g).rnDeriv (ν.map g) y) ∂ν.map g ≤ ∫⁻ x, φ (μ.rnDeriv ν x) ∂ν := by
  have : SigmaFinite (ν.trim hg.comap_le) :=
    ((hg.measurePreserving ν).sigmaFinite_trim_comap_iff_sigmaFinite_trim le_rfl).2
      (by rwa [trim_eq_self])
  rw [lintegral_comp_rnDeriv_map_eq hμν hg
    (hφ.aemeasurable_map_condLExp_rnDeriv hlsc hs hg.comap_le hd)]
  exact hφ.lintegral_comp_condLExp_le hlsc hs hg.comap_le
    (hlsc.comp_aemeasurable (Measure.measurable_rnDeriv μ ν).aemeasurable hd) hd

/-- **Data processing for a sub-σ-algebra.** Let `μ ≪ ν` with `μ` s-finite, and let `m` be a
sub-σ-algebra on which `ν` is σ-finite. Let `φ` be convex and lower semicontinuous on a closed set
containing the values of `dμ/dν`. The integral of `φ` of the density of `μ` with respect to `ν` does
not increase when both measures are restricted to `m`. -/
theorem lintegral_comp_rnDeriv_trim_le [SFinite μ] (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) (hμν : μ ≪ ν) (hm : m ≤ mX)
    [SigmaFinite (ν.trim hm)] (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) :
    ∫⁻ x, φ ((μ.trim hm).rnDeriv (ν.trim hm) x) ∂ν.trim hm ≤ ∫⁻ x, φ (μ.rnDeriv ν x) ∂ν := by
  rw [lintegral_comp_rnDeriv_trim_eq hμν hm (hφ.aemeasurable_map_condLExp_rnDeriv hlsc hs hm hd)]
  exact hφ.lintegral_comp_condLExp_le hlsc hs hm
    (hlsc.comp_aemeasurable (Measure.measurable_rnDeriv μ ν).aemeasurable hd) hd

/-- **Approximation along a filtration.** Let `μ ≪ ν` with `μ` finite and `ν` σ-finite on the
σ-algebras of a filtration `ℱ`. The integrals of a convex function of the densities of the
restrictions of `μ` and `ν` to these σ-algebras converge to the integral for their restrictions to
`⨆ n, ℱ n`, finite or not. -/
theorem tendsto_lintegral_comp_rnDeriv_trim [IsFiniteMeasure μ] (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) (hμν : μ ≪ ν)
    (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) (ℱ : Filtration ℕ mX) [SigmaFiniteFiltration ν ℱ] :
    Tendsto (fun n ↦ ∫⁻ x, φ ((μ.trim (ℱ.le n)).rnDeriv (ν.trim (ℱ.le n)) x) ∂ν.trim (ℱ.le n))
      atTop (𝓝 (∫⁻ x, φ ((μ.trim (iSup_le ℱ.le)).rnDeriv (ν.trim (iSup_le ℱ.le)) x)
        ∂ν.trim (iSup_le ℱ.le))) := by
  have : SigmaFinite (ν.trim (iSup_le ℱ.le)) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  rw [lintegral_comp_rnDeriv_trim_eq hμν (iSup_le ℱ.le)
    (hφ.aemeasurable_map_condLExp_rnDeriv hlsc hs (iSup_le ℱ.le) hd)]
  simp_rw [fun n ↦ lintegral_comp_rnDeriv_trim_eq hμν (ℱ.le n)
    (hφ.aemeasurable_map_condLExp_rnDeriv hlsc hs (ℱ.le n) hd)]
  exact hφ.tendsto_lintegral_comp_condLExp hlsc hs (Measure.lintegral_rnDeriv_lt_top μ ν).ne hd ℱ

/-- **Approximation along maps.** Let `μ ≪ ν` with `μ` finite, and let `g n` be measurable maps for
which the images of `ν` are σ-finite. If the σ-algebras generated by the `g n` increase and `dμ/dν`
is `ν`-almost everywhere equal to a function which is measurable for their supremum, the integrals
of a convex function of the densities of the images of `μ` and `ν` by `g n` converge to the integral
for `μ` and `ν`, finite or not. The condition on `dμ/dν` holds in particular if the supremum is the
whole σ-algebra. -/
theorem tendsto_lintegral_comp_rnDeriv_map [IsFiniteMeasure μ] (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) (hμν : μ ≪ ν)
    (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) {Z : ℕ → Type*} [mZ : ∀ n, MeasurableSpace (Z n)]
    {g : ∀ n, X → Z n} (hg : ∀ n, Measurable (g n)) [∀ n, SigmaFinite (ν.map (g n))]
    (hmono : Monotone fun n ↦ (mZ n).comap (g n))
    (hmeas : AEStronglyMeasurable[⨆ n, (mZ n).comap (g n)] (μ.rnDeriv ν) ν) :
    Tendsto (fun n ↦ ∫⁻ y, φ ((μ.map (g n)).rnDeriv (ν.map (g n)) y) ∂ν.map (g n)) atTop
      (𝓝 (∫⁻ x, φ (μ.rnDeriv ν x) ∂ν)) := by
  let ℱ : Filtration ℕ mX := ⟨fun n ↦ (mZ n).comap (g n), hmono, fun n ↦ (hg n).comap_le⟩
  have hσ (n : ℕ) : SigmaFinite (ν.trim (hg n).comap_le) :=
    (((hg n).measurePreserving ν).sigmaFinite_trim_comap_iff_sigmaFinite_trim le_rfl).2
      (by rw [trim_eq_self]; infer_instance)
  have : SigmaFiniteFiltration ν ℱ := ⟨hσ⟩
  have hle : ⨆ n, ℱ n ≤ mX := iSup_le ℱ.le
  have : SigmaFinite (ν.trim hle) := sigmaFiniteTrim_mono hle (le_iSup ℱ 0)
  have h :=
    hφ.tendsto_lintegral_comp_condLExp hlsc hs (Measure.lintegral_rnDeriv_lt_top μ ν).ne hd ℱ
  have hae : ν⁻[μ.rnDeriv ν | ⨆ n, ℱ n] =ᵐ[ν] μ.rnDeriv ν := by
    refine (condLExp_congr_ae hmeas.ae_eq_mk).trans ?_
    rw [condLExp_eq_self hle ν hmeas.stronglyMeasurable_mk.measurable]
    exact hmeas.ae_eq_mk.symm
  have hlim : ∫⁻ x, φ (ν⁻[μ.rnDeriv ν | ⨆ n, ℱ n] x) ∂ν = ∫⁻ x, φ (μ.rnDeriv ν x) ∂ν :=
    lintegral_congr_ae (hae.fun_comp φ)
  rw [hlim] at h
  simpa only [fun n ↦ lintegral_comp_rnDeriv_map_eq hμν (hg n)
    (hφ.aemeasurable_map_condLExp_rnDeriv hlsc hs (hg n).comap_le hd)] using h

end ConvexOn

/-- **One sequence of finite σ-algebras for all convex functions.** For finite measures `μ ≪ ν`,
there is a filtration of finite σ-algebras along which the integrals of `φ` of the densities of the
restrictions converge to `∫⁻ φ (dμ/dν) dν`, for every `φ` which is convex and lower semicontinuous
on a closed set containing the values of `dμ/dν`. -/
theorem TauCeti.MeasureTheory.exists_filtration_finite_tendsto_lintegral_comp_rnDeriv_trim
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    ∃ ℱ : Filtration ℕ mX, (∀ n, {A | MeasurableSet[ℱ n] A}.Finite) ∧
      ∀ (s : Set ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞), ConvexOn ℝ≥0 s φ → LowerSemicontinuousOn φ s →
        IsClosed s → (∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) →
        Tendsto (fun n ↦ ∫⁻ x, φ ((μ.trim (ℱ.le n)).rnDeriv (ν.trim (ℱ.le n)) x) ∂ν.trim (ℱ.le n))
          atTop (𝓝 (∫⁻ x, φ (μ.rnDeriv ν x) ∂ν)) := by
  obtain ⟨ℱ, hfin, hℱ⟩ :=
    TauCeti.MeasureTheory.exists_filtration_finite_tendsto_lintegral_comp_condLExp (P := ν)
      (Measure.measurable_rnDeriv μ ν).aemeasurable (Measure.lintegral_rnDeriv_lt_top μ ν).ne
  refine ⟨ℱ, hfin, fun s φ hφ hlsc hs hd ↦ ?_⟩
  simp_rw [fun n ↦ lintegral_comp_rnDeriv_trim_eq hμν (ℱ.le n)
    (hφ.aemeasurable_map_condLExp_rnDeriv hlsc hs (ℱ.le n) hd)]
  exact hℱ s φ hφ hlsc hs hd

/-- **The integral of a convex function of a density is a supremum over finite σ-algebras.** For
finite measures `μ ≪ ν`, `∫⁻ φ (dμ/dν) dν` is the supremum of the integrals for the restrictions of
`μ` and `ν` to the finite sub-σ-algebras. -/
theorem ConvexOn.lintegral_comp_rnDeriv_eq_iSup_trim [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hφ : ConvexOn ℝ≥0 s φ) (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) (hμν : μ ≪ ν)
    (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) :
    ∫⁻ x, φ (μ.rnDeriv ν x) ∂ν =
      ⨆ (m : MeasurableSpace X) (hm : m ≤ mX) (_ : {A | MeasurableSet[m] A}.Finite),
        ∫⁻ x, φ ((μ.trim hm).rnDeriv (ν.trim hm) x) ∂ν.trim hm := by
  refine le_antisymm ?_ (iSup_le fun m ↦ iSup₂_le fun hm _ ↦
    hφ.lintegral_comp_rnDeriv_trim_le hlsc hs hμν hm hd)
  obtain ⟨ℱ, hfin, hℱ⟩ :=
    TauCeti.MeasureTheory.exists_filtration_finite_tendsto_lintegral_comp_rnDeriv_trim hμν
  exact le_of_tendsto' (hℱ s φ hφ hlsc hs hd) fun n ↦
    le_iSup_of_le (ℱ n) (le_iSup_of_le (ℱ.le n) (le_iSup_of_le (hfin n) le_rfl))
