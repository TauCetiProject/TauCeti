/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic

/-!
# Densities and essential boundaries under rescaling and isometries

The density of a set at a point is a ratio of two values of the measure on closed balls. It does
not change when the measure is multiplied by a positive finite constant
(`TauCeti.hasDensityAt_smul_measure`), and a measure-preserving isometry carries densities of the
preimage of a set to densities of the set (`IsometryEquiv.hasDensityAt_preimage`). So the
essential boundary is unchanged by such a rescaling (`TauCeti.essentialBoundary_smul_measure`) and
commutes with such isometries (`IsometryEquiv.essentialBoundary_preimage`).
-/

public section

open Metric MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α β : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [PseudoMetricSpace β]
  [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {x : α} {d : ℝ≥0∞}

/-- Densities do not change when the measure is multiplied by a positive finite constant. -/
theorem hasDensityAt_smul_measure {c : ℝ≥0} (hc : c ≠ 0) {s : Set α} :
    HasDensityAt (c • μ) s x d ↔ HasDensityAt μ s x d := by
  simp only [hasDensityAt_iff, smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.2 hc) ENNReal.coe_ne_top]

/-- The essential boundary does not change when the measure is multiplied by a positive finite
constant. -/
theorem essentialBoundary_smul_measure {c : ℝ≥0} (hc : c ≠ 0) (s : Set α) :
    essentialBoundary (c • μ) s = essentialBoundary μ s := by
  ext x
  simp only [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior,
    hasDensityAt_smul_measure hc]

end TauCeti

namespace IsometryEquiv

open TauCeti

variable {α β : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [PseudoMetricSpace β] [MeasurableSpace β] [BorelSpace β] {μ : Measure α} {ν : Measure β}
  {x : α} {d : ℝ≥0∞}

/-- For a measure-preserving isometry `e`, the density of `e ⁻¹' s` at `x` is the density of `s`
at `e x`. -/
theorem hasDensityAt_preimage (e : α ≃ᵢ β) (he : MeasurePreserving e μ ν) {s : Set β} :
    HasDensityAt μ (e ⁻¹' s) x d ↔ HasDensityAt ν s (e x) d := by
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hball (r : ℝ) : closedBall x r = e ⁻¹' closedBall (e x) r := by
    rw [e.preimage_closedBall, e.symm_apply_apply]
  simp only [hasDensityAt_iff, hball, ← preimage_inter, he.measure_preimage_emb hemb]

/-- The essential boundary commutes with measure-preserving isometries. -/
theorem essentialBoundary_preimage (e : α ≃ᵢ β) (he : MeasurePreserving e μ ν) (s : Set β) :
    essentialBoundary μ (e ⁻¹' s) = e ⁻¹' essentialBoundary ν s := by
  ext x
  simp only [mem_preimage, mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior,
    e.hasDensityAt_preimage he]

end IsometryEquiv
