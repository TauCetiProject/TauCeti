/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Topology

/-!
# The vague topology on point measures

Point measures carry the subspace topology of locally finite measures. Thus convergence is
tested against compactly supported continuous functions, superposition is continuous, and
the map sending a location to its Dirac measure is continuous. This topology allows points
to coalesce or to escape every compact set; it does not require their total number to stay
fixed.

The measurable structure is still inherited from measure evaluation. This file does not
identify it with the Borel sigma-algebra of the vague topology.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*,
  Vol. II, 2nd ed., Springer, 2008, §9.1.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- Point measures carry the subspace vague topology of locally finite measures. -/
instance : TopologicalSpace (PointMeasure S) :=
  TopologicalSpace.induced toLocallyFinite inferInstance

/-- Forgetting integer-valuedness embeds point measures into locally finite measures. -/
theorem isEmbedding_toLocallyFinite :
    IsEmbedding (toLocallyFinite : PointMeasure S → LocallyFiniteMeasure S) :=
  toLocallyFinite_injective.isEmbedding_induced

/-- The inclusion into locally finite measures is vaguely continuous. -/
@[fun_prop]
theorem continuous_toLocallyFinite :
    Continuous (toLocallyFinite : PointMeasure S → LocallyFiniteMeasure S) :=
  isEmbedding_toLocallyFinite.continuous

/-- Vague convergence of point measures is convergence of all compactly supported continuous
real test integrals. -/
theorem tendsto_iff_forall_integral_tendsto {ι : Type*} {l : Filter ι}
    {ξs : ι → PointMeasure S} {ξ : PointMeasure S} :
    Tendsto ξs l (𝓝 ξ) ↔ ∀ f : C_c(S, ℝ),
      Tendsto (fun i ↦ ∫ x, f x ∂(ξs i : Measure S)) l
        (𝓝 (∫ x, f x ∂(ξ : Measure S))) := by
  rw [isEmbedding_toLocallyFinite.tendsto_nhds_iff,
    LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [Function.comp_apply, toMeasure_toLocallyFinite]

/-- Continuity of a point-measure-valued family is tested on compactly supported continuous
real functions. -/
theorem continuous_iff_forall_continuous_integral {Y : Type*} [TopologicalSpace Y]
    {N : Y → PointMeasure S} :
    Continuous N ↔ ∀ f : C_c(S, ℝ),
      Continuous (fun y ↦ ∫ x, f x ∂(N y : Measure S)) := by
  rw [isEmbedding_toLocallyFinite.continuous_iff,
    LocallyFiniteMeasure.continuous_iff_forall_continuous_integral]
  simp only [Function.comp_apply, toMeasure_toLocallyFinite]

/-- Integration against a compactly supported continuous test is vaguely continuous. -/
@[fun_prop]
theorem continuous_integral (f : C_c(S, ℝ)) :
    Continuous (fun ξ : PointMeasure S ↦ ∫ x, f x ∂(ξ : Measure S)) :=
  continuous_iff_forall_continuous_integral.1 continuous_id f

section Operations

variable [OpensMeasurableSpace S]

/-- Superposition of point measures is jointly vaguely continuous. -/
instance : ContinuousAdd (PointMeasure S) where
  continuous_add := isEmbedding_toLocallyFinite.continuous_iff.2 <| by
    simpa only [Function.comp_def, toLocallyFinite_add] using
      continuous_add.comp₂ (continuous_toLocallyFinite.comp continuous_fst)
        (continuous_toLocallyFinite.comp continuous_snd)

/-- Moving a point continuously moves its Dirac measure vaguely. -/
@[fun_prop]
theorem continuous_dirac : Continuous (PointMeasure.dirac (S := S)) :=
  continuous_iff_forall_continuous_integral.2 fun f ↦ by
    simpa only [toMeasure_dirac,
      integral_dirac' _ _ (map_continuous f).stronglyMeasurable] using map_continuous f

end Operations

/-- Point measures inherit Hausdorffness from locally finite measures. -/
instance [T2Space (LocallyFiniteMeasure S)] : T2Space (PointMeasure S) :=
  isEmbedding_toLocallyFinite.t2Space

end TauCeti.PointMeasure
