/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Products of measures with smooth positive densities

Let `M` and `N` be second countable Hausdorff manifolds without boundary, modelled on `ℝⁿ` and
`ℝᵐ`, and chart `M × N` on `ℝⁿ⁺ᵐ` by the product charts followed by the identification
`EuclideanSpace.finAddEquivProd` of `ℝⁿ⁺ᵐ` with `ℝⁿ × ℝᵐ` (`TauCeti.prodEuclideanChartedSpace`), as
theories stated for manifolds modelled on `ℝᵈ` require; for instance the classical
pseudodifferential operators between bundles and their realizations in `L²`. This file shows that
if measures `μ` on `M` and `ν` on `N`, finite on compact sets, have smooth positive densities
(`TauCeti.HasSmoothPositiveDensity`), then so has the product measure `μ ⊗ ν` on `M × N` for these
charts (`TauCeti.HasSmoothPositiveDensity.prod`). So the analysis on `M × N` that is stated for a
measure with a smooth positive density, such as formal adjoints and `L²` realizations of operators
on the external tensor product of two bundles, applies to `μ ⊗ ν`, the measure for which `L²` of
the external tensor product is the completed tensor product of the two `L²` spaces.

## The argument

In the preferred chart at `(x, y)`, the product of the charts `e₁` at `x` and `e₂` at `y` followed
by `ℝⁿ × ℝᵐ ≃ ℝⁿ⁺ᵐ`, the measure `μ ⊗ ν` reads as

`w(z) dz`, where `w(z) = w₁(z₁) w₂(z₂)` for `(z₁, z₂) = finAddEquivProd z`,

with `w₁ (z₁) dz₁` and `w₂ (z₂) dz₂` the readings of `μ` and `ν` in `e₁` and `e₂`
(`TauCeti.HasSmoothPositiveDensity.exists_map_restrict_source_eq_withDensity`): the reading of a
product measure in a product chart is the product of the readings, a product of weighted measures
is weighted by the product of the weights (`MeasureTheory.prod_withDensity₀`), and the
identification `ℝⁿ⁺ᵐ ≃ ℝⁿ × ℝᵐ` preserves volume
(`EuclideanSpace.volume_preserving_finAddEquivProd`). The weight `w` is smooth and positive on the
chart target. The charts of the maximal atlas of `M × N` are not products, but a measure with a
smooth positive density in every preferred chart has one in every chart of the maximal atlas
(`TauCeti.hasSmoothPositiveDensity_of_forall_chartAt`).

## Main results

* `TauCeti.HasSmoothPositiveDensity.prod`: the product of two measures with smooth positive
  densities, finite on compact sets, has a smooth positive density for the Euclidean product
  charts `TauCeti.prodEuclideanChartedSpace`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16,
  the section on densities.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace TauCeti

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [MeasurableSpace M]
  [MeasurableSpace N] [BorelSpace M] [BorelSpace N] {μ : Measure M} {ν : Measure N}

/-- **A product measure in a Euclidean product chart.** Let `e₁` and `e₂` be charts of `M` and `N`
in which `μ` and `ν` read as `w₁(z₁) dz₁` and `w₂(z₂) dz₂` on the chart targets, with `w₁` and
`w₂` continuous there and `w₁` nonnegative. Then `μ ⊗ ν` reads in the chart `Φ⁻¹ ∘ (e₁ × e₂)` of
`M × N` on `ℝⁿ⁺ᵐ`, where `Φ = EuclideanSpace.finAddEquivProd`, as `w₁(z₁) w₂(z₂) dz` with
`(z₁, z₂) = Φ z`. -/
private theorem map_restrict_prod_eq_withDensity [SFinite μ] [SFinite ν]
    {e₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {e₂ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))} {w₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₂ : EuclideanSpace ℝ (Fin m) → ℝ} (hw₁ : ContinuousOn w₁ e₁.target)
    (hw₂ : ContinuousOn w₂ e₂.target) (hw₁0 : ∀ y ∈ e₁.target, 0 ≤ w₁ y)
    (h₁ : (μ.restrict e₁.source).map e₁ =
      (volume.restrict e₁.target).withDensity fun y ↦ ENNReal.ofReal (w₁ y))
    (h₂ : (ν.restrict e₂.source).map e₂ =
      (volume.restrict e₂.target).withDensity fun y ↦ ENNReal.ofReal (w₂ y)) :
    ((μ.prod ν).restrict (e₁.source ×ˢ e₂.source)).map
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm ∘ Prod.map e₁ e₂) =
      (volume.restrict (EuclideanSpace.finAddEquivProd ⁻¹' (e₁.target ×ˢ e₂.target))).withDensity
        fun z ↦ ENNReal.ofReal (w₁ (EuclideanSpace.finAddEquivProd z).1 *
          w₂ (EuclideanSpace.finAddEquivProd z).2) := by
  set Φ := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)
  set Ψ := Φ.toHomeomorph.toMeasurableEquiv.symm
  have hΨcoe : ⇑Ψ = Φ.symm := by
    simp only [Ψ, Homeomorph.toMeasurableEquiv_symm_coe,
      ContinuousLinearEquiv.coe_symm_toHomeomorph]
  have hΨ : MeasurePreserving Ψ (volume.prod volume) volume :=
    MeasurePreserving.symm Φ.toHomeomorph.toMeasurableEquiv (by
      simpa only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
        Measure.volume_eq_prod] using
        EuclideanSpace.volume_preserving_finAddEquivProd)
  have hT₁ : MeasurableSet e₁.target := e₁.open_target.measurableSet
  have hT₂ : MeasurableSet e₂.target := e₂.open_target.measurableSet
  have hae₁ : AEMeasurable e₁ (μ.restrict e₁.source) :=
    e₁.continuousOn.aemeasurable e₁.open_source.measurableSet
  have hae₂ : AEMeasurable e₂ (ν.restrict e₂.source) :=
    e₂.continuousOn.aemeasurable e₂.open_source.measurableSet
  -- Read `μ ⊗ ν` in `e₁ × e₂` as the product of the two readings, then move it along `Φ⁻¹`.
  rw [← Measure.prod_restrict, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (hae₁.prodMap hae₂), ← Measure.map_prod_map_of_aemeasurable _ _ hae₁ hae₂, h₁, h₂,
    prod_withDensity₀ (hw₁.aemeasurable hT₁).ennreal_ofReal (hw₂.aemeasurable hT₂).ennreal_ofReal,
    Measure.prod_restrict, ← hΨcoe]
  have hres : ((volume.prod volume).restrict (e₁.target ×ˢ e₂.target)).map Ψ =
      volume.restrict (Φ ⁻¹' (e₁.target ×ˢ e₂.target)) := by
    rw [← hΨ.map_eq, Ψ.restrict_map]
    congr 2
    ext z
    simp [Ψ]
  rw [MeasurableEquiv.map_withDensity, hres]
  refine withDensity_congr_ae ((ae_restrict_mem
    ((hT₁.prod hT₂).preimage Φ.continuous.measurable)).mono fun z hz ↦ ?_)
  simp only [Ψ, MeasurableEquiv.symm_symm, Homeomorph.toMeasurableEquiv_coe,
    ContinuousLinearEquiv.coe_toHomeomorph]
  rw [ENNReal.ofReal_mul (hw₁0 _ hz.1)]

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]

/-- **Products of smooth positive densities.** Let `μ` and `ν` be measures with smooth positive
densities, finite on compact sets, on second countable Hausdorff manifolds `M` and `N` without
boundary, modelled on `ℝⁿ` and `ℝᵐ`. Then the product measure `μ ⊗ ν` has a smooth positive
density on `M × N`, charted on `ℝⁿ⁺ᵐ` by `TauCeti.prodEuclideanChartedSpace`. The proof exhibits,
in the preferred chart at `(x, y)`, the product of the chart densities of `μ` at `x` and `ν` at
`y`. -/
theorem HasSmoothPositiveDensity.prod (hμ : HasSmoothPositiveDensity (EuclideanSpace ℝ (Fin n)) μ)
    (hν : HasSmoothPositiveDensity (EuclideanSpace ℝ (Fin m)) ν) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    HasSmoothPositiveDensity (EuclideanSpace ℝ (Fin (n + m))) (μ.prod ν) := by
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N) ∞
  -- Locally compact and second countable, so `μ` and `ν` are σ-finite.
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) N
  refine hasSmoothPositiveDensity_of_forall_chartAt fun x ↦ ?_
  set e₁ := chartAt (EuclideanSpace ℝ (Fin n)) x.1
  set e₂ := chartAt (EuclideanSpace ℝ (Fin m)) x.2
  set Φ := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)
  obtain ⟨w₁, hw₁, hw₁pos, h₁⟩ :=
    hμ.exists_map_restrict_source_eq_withDensity (IsManifold.chart_mem_maximalAtlas x.1)
  obtain ⟨w₂, hw₂, hw₂pos, h₂⟩ :=
    hν.exists_map_restrict_source_eq_withDensity (IsManifold.chart_mem_maximalAtlas x.2)
  -- The preferred chart at `x` is `Φ⁻¹ ∘ (e₁ × e₂)`, from `e₁.source ×ˢ e₂.source` onto
  -- `Φ ⁻¹' (e₁.target ×ˢ e₂.target)`.
  have hsrc : (chartAt (EuclideanSpace ℝ (Fin (n + m))) x).source = e₁.source ×ˢ e₂.source := by
    simp [e₁, e₂]
  have htgt : (chartAt (EuclideanSpace ℝ (Fin (n + m))) x).target =
      Φ ⁻¹' (e₁.target ×ˢ e₂.target) := by
    ext z
    simp [e₁, e₂, Φ]
  have hcoe : ⇑(chartAt (EuclideanSpace ℝ (Fin (n + m))) x) = Φ.symm ∘ Prod.map e₁ e₂ := by
    rw [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.coe_trans,
      OpenPartialHomeomorph.prod_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      ContinuousLinearEquiv.coe_toHomeomorph, Prod.map_def]
  rw [hsrc, htgt, hcoe]
  refine ⟨fun z ↦ w₁ (Φ z).1 * w₂ (Φ z).2,
    (hw₁.comp (s := Φ ⁻¹' (e₁.target ×ˢ e₂.target)) Φ.contDiff.fst.contDiffOn
      fun z hz ↦ hz.1).mul
      (hw₂.comp (s := Φ ⁻¹' (e₁.target ×ˢ e₂.target)) Φ.contDiff.snd.contDiffOn fun z hz ↦ hz.2),
    fun z hz ↦ mul_pos (hw₁pos _ hz.1) (hw₂pos _ hz.2),
    map_restrict_prod_eq_withDensity hw₁.continuousOn hw₂.continuousOn
      (fun y hy ↦ (hw₁pos y hy).le) h₁ h₂⟩

end TauCeti
