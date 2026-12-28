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
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import TauCeti.MeasureTheory.Constructions.BorelSpace.Semicontinuous
import TauCeti.MeasureTheory.Function.ConditionalLExpectation.Jensen
import TauCeti.Probability.Martingale.Convergence.CondLExp

/-!
# Integrals of convex functions of a density

Let `μ ≪ ν` with `μ` finite, and let `φ : ℝ≥0∞ → ℝ≥0∞` be convex and lower semicontinuous on a
closed set which contains the values of the density `dμ/dν`. This file studies the integral
`∫⁻ φ (dμ/dν) dν` when the two measures are observed through a measurable map or restricted to a
sub-σ-algebra.

* *Data processing*: the integral does not increase. The new density is the conditional expectation
  of `dμ/dν`, so this is the conditional Jensen inequality.
* *Approximation*: along a filtration the integrals for the restrictions converge to the integral
  for the restrictions to the supremum of the filtration, and similarly for the images by maps
  whose σ-algebras increase to the whole σ-algebra. There is one filtration of finite
  σ-algebras, depending on `μ` and `ν` only, along which they converge to `∫⁻ φ (dμ/dν) dν` for
  every `φ`. In particular this integral is the supremum of its values on finite σ-algebras.

No hypothesis is made on the measurable spaces, and all values may be infinite. The case of two
arbitrary finite measures `μ` and `ν` is covered by taking `μ + ν` as the second measure: the
`f`-divergence of `μ` and `ν` is `∫⁻ φ (dμ/d(μ + ν)) d(μ + ν)` for a function `φ` which is convex
on `[0, 1]`, and `dμ/d(μ + ν) ≤ 1`.

For a real-valued convex function `f` with `f (dμ/dν)` integrable, data processing for a map is
`ConvexOn.integral_comp_rnDeriv_map_le`, about Bochner integrals.

## Main results

* `ConvexOn.lintegral_comp_rnDeriv_map_eq`, `ConvexOn.lintegral_comp_rnDeriv_trim_eq`: the integrals
  for the images and the restrictions, in terms of a conditional expectation of `dμ/dν`.
* `ConvexOn.lintegral_comp_rnDeriv_map_le`, `ConvexOn.lintegral_comp_rnDeriv_trim_le`: data
  processing.
* `ConvexOn.tendsto_lintegral_comp_rnDeriv_trim`, `ConvexOn.tendsto_lintegral_comp_rnDeriv_map`:
  convergence along a filtration, and along maps which generate the σ-algebra in the limit.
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
  [IsFiniteMeasure μ] {s : Set ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞}

namespace ConvexOn

/-- The integral of a convex function `φ` of the density of the images of `μ` and `ν` by `g` is the
integral of `φ` of the conditional expectation of `dμ/dν` given `g`. -/
theorem lintegral_comp_rnDeriv_map_eq (hφ : ConvexOn ℝ≥0 s φ) (hlsc : LowerSemicontinuousOn φ s)
    (hs : IsClosed s) (hμν : μ ≪ ν) {g : X → Y} (hg : Measurable g) [SigmaFinite (ν.map g)]
    (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) :
    ∫⁻ y, φ ((μ.map g).rnDeriv (ν.map g) y) ∂ν.map g =
      ∫⁻ x, φ (ν⁻[μ.rnDeriv ν | mY.comap g] x) ∂ν := by
  have : SigmaFinite (ν.trim hg.comap_le) :=
    .of_map _ (comap_measurable g).aemeasurable ((map_trim_comap hg).symm ▸ inferInstance)
  have hmem : ∀ᵐ y ∂ν.map g, (μ.map g).rnDeriv (ν.map g) y ∈ s := by
    refine (ae_map_iff hg.aemeasurable (hs.measurableSet.preimage (by fun_prop))).2 ?_
    filter_upwards [rnDeriv_map hμν hg, hφ.1.condLExp_mem hs hg.comap_le (by fun_prop) hd]
      with x hx hxs
    rwa [hx]
  refine (lintegral_map' (hlsc.comp_aemeasurable hs.measurableSet (by fun_prop) hmem)
    hg.aemeasurable).trans (lintegral_congr_ae ?_)
  filter_upwards [rnDeriv_map hμν hg] with x hx
  rw [Function.comp_apply, hx]

/-- The integral of a convex function `φ` of the density of the restrictions of `μ` and `ν` to a
sub-σ-algebra `m` is the integral of `φ` of the conditional expectation of `dμ/dν` given `m`. -/
theorem lintegral_comp_rnDeriv_trim_eq (hφ : ConvexOn ℝ≥0 s φ) (hlsc : LowerSemicontinuousOn φ s)
    (hs : IsClosed s) (hμν : μ ≪ ν) (hm : m ≤ mX) [hσ : SigmaFinite (ν.trim hm)]
    (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) :
    ∫⁻ x, φ ((μ.trim hm).rnDeriv (ν.trim hm) x) ∂ν.trim hm =
      ∫⁻ x, φ (ν⁻[μ.rnDeriv ν | m] x) ∂ν := by
  rw [trim_eq_map] at hσ
  simp_rw [trim_eq_map]
  rw [hφ.lintegral_comp_rnDeriv_map_eq hlsc hs hμν (measurable_id'' hm) hd,
    MeasurableSpace.comap_id]

/-- **Data processing for a measurable map.** The integral of a convex function of the density of
`μ` with respect to `ν` does not increase when both measures are replaced by their images. -/
theorem lintegral_comp_rnDeriv_map_le (hφ : ConvexOn ℝ≥0 s φ) (hlsc : LowerSemicontinuousOn φ s)
    (hs : IsClosed s) (hμν : μ ≪ ν) {g : X → Y} (hg : Measurable g) [SigmaFinite (ν.map g)]
    (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) :
    ∫⁻ y, φ ((μ.map g).rnDeriv (ν.map g) y) ∂ν.map g ≤ ∫⁻ x, φ (μ.rnDeriv ν x) ∂ν := by
  have : SigmaFinite (ν.trim hg.comap_le) :=
    .of_map _ (comap_measurable g).aemeasurable ((map_trim_comap hg).symm ▸ inferInstance)
  rw [hφ.lintegral_comp_rnDeriv_map_eq hlsc hs hμν hg hd]
  exact hφ.lintegral_comp_condLExp_le hlsc hs hg.comap_le (by fun_prop) hd

/-- **Data processing for a sub-σ-algebra.** The integral of a convex function of the density of `μ`
with respect to `ν` does not increase when both measures are restricted to a sub-σ-algebra. -/
theorem lintegral_comp_rnDeriv_trim_le (hφ : ConvexOn ℝ≥0 s φ) (hlsc : LowerSemicontinuousOn φ s)
    (hs : IsClosed s) (hμν : μ ≪ ν) (hm : m ≤ mX) [SigmaFinite (ν.trim hm)]
    (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) :
    ∫⁻ x, φ ((μ.trim hm).rnDeriv (ν.trim hm) x) ∂ν.trim hm ≤ ∫⁻ x, φ (μ.rnDeriv ν x) ∂ν := by
  rw [hφ.lintegral_comp_rnDeriv_trim_eq hlsc hs hμν hm hd]
  exact hφ.lintegral_comp_condLExp_le hlsc hs hm (by fun_prop) hd

/-- **Approximation along a filtration.** The integrals of a convex function of the densities of the
restrictions of `μ` and `ν` to the σ-algebras of a filtration `ℱ` converge to the integral for
their restrictions to `⨆ n, ℱ n`, finite or not. -/
theorem tendsto_lintegral_comp_rnDeriv_trim [IsFiniteMeasure ν] (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) (hμν : μ ≪ ν)
    (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) (ℱ : Filtration ℕ mX) :
    Tendsto (fun n ↦ ∫⁻ x, φ ((μ.trim (ℱ.le n)).rnDeriv (ν.trim (ℱ.le n)) x) ∂ν.trim (ℱ.le n))
      atTop (𝓝 (∫⁻ x, φ ((μ.trim (iSup_le ℱ.le)).rnDeriv (ν.trim (iSup_le ℱ.le)) x)
        ∂ν.trim (iSup_le ℱ.le))) := by
  rw [hφ.lintegral_comp_rnDeriv_trim_eq hlsc hs hμν (iSup_le ℱ.le) hd]
  simp_rw [fun n ↦ hφ.lintegral_comp_rnDeriv_trim_eq hlsc hs hμν (ℱ.le n) hd]
  exact hφ.tendsto_lintegral_comp_condLExp hlsc hs (by fun_prop)
    (Measure.lintegral_rnDeriv_lt_top μ ν).ne hd ℱ

/-- **Approximation along maps.** If the σ-algebras generated by measurable maps `g n` increase to
the whole σ-algebra, the integrals of a convex function of the densities of the images of `μ` and
`ν` by `g n` converge to the integral for `μ` and `ν`, finite or not. -/
theorem tendsto_lintegral_comp_rnDeriv_map [IsFiniteMeasure ν] (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) (hμν : μ ≪ ν)
    (hd : ∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) {Z : ℕ → Type*} [mZ : ∀ n, MeasurableSpace (Z n)]
    {g : ∀ n, X → Z n} (hg : ∀ n, Measurable (g n))
    (hmono : Monotone fun n ↦ (mZ n).comap (g n)) (hsup : ⨆ n, (mZ n).comap (g n) = mX) :
    Tendsto (fun n ↦ ∫⁻ y, φ ((μ.map (g n)).rnDeriv (ν.map (g n)) y) ∂ν.map (g n)) atTop
      (𝓝 (∫⁻ x, φ (μ.rnDeriv ν x) ∂ν)) := by
  let ℱ : Filtration ℕ mX := ⟨fun n ↦ (mZ n).comap (g n), hmono, fun n ↦ (hg n).comap_le⟩
  have hℱ : ⨆ n, ℱ n = mX := hsup
  have h := hφ.tendsto_lintegral_comp_condLExp hlsc hs (Measure.measurable_rnDeriv μ ν).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top μ ν).ne hd ℱ
  rw [hℱ, condLExp_eq_self le_rfl ν (Measure.measurable_rnDeriv μ ν)] at h
  simpa only [fun n ↦ hφ.lintegral_comp_rnDeriv_map_eq hlsc hs hμν (hg n) hd] using h

end ConvexOn

/-- **One sequence of finite σ-algebras for all convex functions.** For finite measures `μ ≪ ν`,
there is a filtration of finite σ-algebras along which the integrals of `φ` of the densities of the
restrictions converge to `∫⁻ φ (dμ/dν) dν`, for every `φ` which is convex and lower semicontinuous
on a closed set containing the values of `dμ/dν`. -/
theorem TauCeti.MeasureTheory.exists_filtration_finite_tendsto_lintegral_comp_rnDeriv_trim
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    ∃ ℱ : Filtration ℕ mX, (∀ n, {A | MeasurableSet[ℱ n] A}.Finite) ∧
      ∀ (s : Set ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞), ConvexOn ℝ≥0 s φ → LowerSemicontinuousOn φ s →
        IsClosed s → (∀ᵐ x ∂ν, μ.rnDeriv ν x ∈ s) →
        Tendsto (fun n ↦ ∫⁻ x, φ ((μ.trim (ℱ.le n)).rnDeriv (ν.trim (ℱ.le n)) x) ∂ν.trim (ℱ.le n))
          atTop (𝓝 (∫⁻ x, φ (μ.rnDeriv ν x) ∂ν)) := by
  obtain ⟨ℱ, hfin, hℱ⟩ :=
    TauCeti.MeasureTheory.exists_filtration_finite_tendsto_lintegral_comp_condLExp (P := ν)
      (Measure.measurable_rnDeriv μ ν).aemeasurable (Measure.lintegral_rnDeriv_lt_top μ ν).ne
  refine ⟨ℱ, hfin, fun s φ hφ hlsc hs hd ↦ ?_⟩
  simp_rw [fun n ↦ hφ.lintegral_comp_rnDeriv_trim_eq hlsc hs hμν (ℱ.le n) hd]
  exact hℱ s φ hφ hlsc hs hd

/-- **The integral of a convex function of a density is a supremum over finite σ-algebras.** For
finite measures `μ ≪ ν`, `∫⁻ φ (dμ/dν) dν` is the supremum of the integrals for the restrictions of
`μ` and `ν` to the finite sub-σ-algebras. -/
theorem ConvexOn.lintegral_comp_rnDeriv_eq_iSup_trim [IsFiniteMeasure ν] (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) (hμν : μ ≪ ν)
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
