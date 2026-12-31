/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap
public import TauCeti.Geometry.Manifold.Measure.PositiveDensity
import TauCeti.Geometry.Manifold.ExtChartAt.PartialHomeomorph
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Chart almost-everywhere measurability and density measures

For a positive continuous density measure `μ` on a manifold `M`
(`TauCeti.IsPositiveDensityMeasure`), a map `u : M → N` into a measurable space is chart
almost-everywhere measurable (`TauCeti.IsChartAEMeasurableMap`) exactly when it is almost
everywhere measurable for `μ`, provided `M` is Lindelöf
(`TauCeti.IsPositiveDensityMeasure.isChartAEMeasurableMap_iff`). In
particular almost everywhere measurability is the same for all such measures, for instance for the
Riemannian volume measures of all continuous metrics. For maps into a second-countable
pseudo-metrizable space with its Borel sets, this is almost everywhere strong measurability
(`TauCeti.IsPositiveDensityMeasure.isChartAEMeasurableMap_iff_aestronglyMeasurable`). On a compact
set, chart almost-everywhere measurability gives almost everywhere measurability without the
Lindelöf assumption (`TauCeti.IsPositiveDensityMeasure.aemeasurable_restrict_of_isCompact`). The
distance from such a map to a point is in `Lᵖ(μ)` when it is dominated by an affine function of a
function in `Lᵖ(μ)` whose constant term is in `Lᵖ(μ)`
(`TauCeti.IsChartAEMeasurableMap.memLp_dist_of_le`).

* By `PartialHomeomorph.aemeasurable_restrict_source_iff`, almost everywhere measurability on the
  source of a preferred chart transports to the chart target. There the image of `μ` is `volume`
  weighted by a positive density, which has the same null sets
  (`TauCeti.IsPositiveDensityMeasure.aemeasurable_restrict_extChartAt_source_iff`).
* Countably many chart sources cover a Lindelöf `M`, and almost everywhere measurability for `μ`
  is almost everywhere measurability on each of them.

Thus almost everywhere measurability of maps out of a manifold needs no choice of measure, as
Sobolev maps between manifolds require.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (measurability on a
  manifold and positive density measures with the chartwise null sets).
-/

public section

open MeasureTheory Set
open scoped ENNReal Manifold

namespace TauCeti

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace N] {u : M → N} [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Almost everywhere measurability in a chart.** For a positive continuous density measure `μ`,
a map is almost everywhere measurable for `μ` on the source of the preferred chart at `x` exactly
when its chart representative is almost everywhere measurable on the chart target for `volume`. -/
theorem IsPositiveDensityMeasure.aemeasurable_restrict_extChartAt_source_iff
    (hμ : IsPositiveDensityMeasure I μ) (x : M) :
    AEMeasurable u (μ.restrict (extChartAt I x).source) ↔
      AEMeasurable (u ∘ (extChartAt I x).symm) (volume.restrict (extChartAt I x).target) := by
  have htransport := (extChartAtPartialHomeomorph I x).aemeasurable_restrict_source_iff
    (μ := μ) (f := u)
    (by rw [extChartAtPartialHomeomorph_source]; exact (isOpen_extChartAt_source x).measurableSet)
    (by rw [extChartAtPartialHomeomorph_target]; exact measurableSet_extChartAt_target x)
  rw [extChartAtPartialHomeomorph_source, extChartAtPartialHomeomorph_coe,
    extChartAtPartialHomeomorph_coe_symm] at htransport
  obtain ⟨w, hwc, hwpos, hw⟩ := hμ.exists_density x volume
  rw [htransport, hw]
  -- A positive density has the same null sets as `volume` on the chart target.
  have hac : volume.restrict (extChartAt I x).target ≪
      (volume.restrict (extChartAt I x).target).withDensity fun y ↦ ENNReal.ofReal (w y) :=
    absolutelyContinuous_withDensity_ofReal (hwc.aemeasurable (measurableSet_extChartAt_target x))
      (ae_restrict_of_forall_mem (measurableSet_extChartAt_target x) hwpos)
  exact ⟨fun h ↦ h.mono_ac hac, fun h ↦ h.mono_ac (withDensity_absolutelyContinuous _ _)⟩

/-- **Chart measurability for a density measure.** On a Lindelöf manifold, a map is chart
almost-everywhere measurable exactly when it is almost everywhere measurable for a positive
continuous density measure `μ`. In particular almost everywhere measurability is the same for all
such measures. -/
theorem IsPositiveDensityMeasure.isChartAEMeasurableMap_iff [LindelofSpace M]
    (hμ : IsPositiveDensityMeasure I μ) : IsChartAEMeasurableMap I u ↔ AEMeasurable u μ := by
  refine TauCeti.isChartAEMeasurableMap_iff.trans ⟨fun hu ↦ ?_, fun hu x ↦
    (hμ.aemeasurable_restrict_extChartAt_source_iff x).1 hu.restrict⟩
  -- Countably many chart sources cover `M`.
  obtain ⟨s, hs, hcover⟩ := countable_cover_nhds fun x : M ↦
    (isOpen_extChartAt_source (I := I) x).mem_nhds (mem_extChartAt_source x)
  have : Countable s := hs.to_subtype
  rw [← Measure.restrict_univ (μ := μ), ← hcover, biUnion_eq_iUnion, aemeasurable_iUnion_iff]
  exact fun x ↦ (hμ.aemeasurable_restrict_extChartAt_source_iff x).2 (hu x)

/-- On a compact set, a chart almost-everywhere measurable map is almost everywhere measurable for
every positive continuous density measure. The manifold need not be Lindelöf. -/
theorem IsPositiveDensityMeasure.aemeasurable_restrict_of_isCompact
    (hμ : IsPositiveDensityMeasure I μ) (hu : IsChartAEMeasurableMap I u) {K : Set M}
    (hK : IsCompact K) : AEMeasurable u (μ.restrict K) :=
  hK.induction_on (p := fun s ↦ AEMeasurable u (μ.restrict s)) (by simp)
    (fun _ _ hst ht ↦ ht.mono_set hst) (fun _ _ hs ht ↦ aemeasurable_union_iff.2 ⟨hs, ht⟩)
    fun x _ ↦ ⟨_, mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds x),
      (hμ.aemeasurable_restrict_extChartAt_source_iff x).2
        (TauCeti.isChartAEMeasurableMap_iff.1 hu x)⟩

/-- For maps into a second-countable pseudo-metrizable space with its Borel sets, chart
almost-everywhere measurability is almost everywhere strong measurability for a positive continuous
density measure on a Lindelöf manifold. -/
theorem IsPositiveDensityMeasure.isChartAEMeasurableMap_iff_aestronglyMeasurable
    [LindelofSpace M] {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F] {v : M → F}
    (hμ : IsPositiveDensityMeasure I μ) :
    IsChartAEMeasurableMap I v ↔ AEStronglyMeasurable v μ :=
  hμ.isChartAEMeasurableMap_iff.trans aestronglyMeasurable_iff_aemeasurable.symm

/-- A chart almost-everywhere measurable map whose distance to `z₀` is at most `A + B * d`, for a
function `d` in `Lᵖ(μ)`, has distance to `z₀` in `Lᵖ(μ)`, if the constant `A` is in `Lᵖ(μ)`. -/
theorem IsChartAEMeasurableMap.memLp_dist_of_le [LindelofSpace M] {P : Type*} [PseudoMetricSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] {w : M → P} {z₀ : P} {d : M → ℝ} {A B : ℝ}
    {p : ℝ≥0∞} (hw : IsChartAEMeasurableMap I w) (hμ : IsPositiveDensityMeasure I μ)
    (hd : MemLp d p μ) (hA : MemLp (fun _ : M ↦ A) p μ)
    (h : ∀ᵐ x ∂μ, dist (w x) z₀ ≤ A + B * d x) : MemLp (fun x ↦ dist (w x) z₀) p μ := by
  refine (hA.add (hd.const_smul B)).mono (hμ.isChartAEMeasurableMap_iff_aestronglyMeasurable.1
    ((continuous_id.dist continuous_const).measurable.comp_isChartAEMeasurableMap hw))
    (h.mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hx.trans (le_abs_self _)

end TauCeti
