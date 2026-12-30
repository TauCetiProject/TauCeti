/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Affine images of restricted Haar measures

Restricting `Measure.map_affine_addHaar_eq_smul` gives a bound on the pushforward when the
affine map takes the source into the target. This allows changes of variables on arbitrary sets.
-/

public section

namespace MeasureTheory.Measure

/-- An invertible affine map taking `U` into `V` pushes Haar measure on `U` to at most
Haar measure on `V` scaled by the reciprocal absolute determinant. -/
theorem map_restrict_affine_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E) (b : E) {U V : Set E} (hUV : Set.MapsTo (fun x ↦ B x + b) U V) :
    (μ.restrict U).map (fun x ↦ B x + b) ≤
      ENNReal.ofReal |(B : E →L[ℝ] E).det|⁻¹ • μ.restrict V := by
  have he : MeasurableEmbedding (fun x ↦ B x + b) :=
    (measurableEmbedding_addRight b).comp B.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmap : μ.map (fun x ↦ B x + b) = ENNReal.ofReal |(B : E →L[ℝ] E).det|⁻¹ • μ := by
    simpa only [add_comm b, abs_inv, ContinuousLinearEquiv.det_coe] using
      μ.map_affine_addHaar_eq_smul B b
  rw [← Measure.restrict_smul, ← hmap, he.restrict_map]
  exact Measure.map_mono (Measure.restrict_mono hUV.subset_preimage le_rfl) he.measurable

end MeasureTheory.Measure
