/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.TransportationDistance.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Sturm distance to a point

A measure-preserving map that moves each point at least twice as far as its distance to a
center gives a matching lower bound for the cost of gluing the center to a singleton.
Point reflection in a real normed affine space realizes this displacement exactly.

See K.-T. Sturm, *On the geometry of metric measure spaces I*, Lemma 3.5(i), for the
quadratic distance-to-a-point characterization by metric variance.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace TauCeti

/-- If a measure-preserving self-map moves every point at least twice its distance from
`c`, the Sturm distance to a singleton equals the extended Lᵖ seminorm about `c`. -/
theorem sturmEDist_dirac_unit_of_measurePreserving {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c : X} {R : X → X} (hR : MeasurePreserving R μ μ)
    (hRdist : ∀ x, 2 * edist c x ≤ edist (R x) x) :
    sturmEDist p μ (dirac ()) = eLpNorm (fun x ↦ edist c x) p μ := by
  apply le_antisymm
  · simpa using sturmEDist_le_eLpNorm_add_eLpNorm hp c () μ (dirac ())
  rw [sturmEDist_comm]
  apply le_sturmEDist
  intro f hf π hπ
  let g : X → ℝ≥0∞ := fun x ↦ f () x
  let d : X → ℝ≥0∞ := fun x ↦ edist c x
  have hg : AEStronglyMeasurable g μ :=
    (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hd : AEStronglyMeasurable d μ := (continuous_const.edist continuous_id).aestronglyMeasurable
  have hnorm : eLpNorm (g ∘ R) p μ = eLpNorm g p μ := eLpNorm_comp_measurePreserving hg hR
  rw [hπ.eLpNorm_dirac_left hf.continuous.aestronglyMeasurable]
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
  calc
    2 * eLpNorm d p μ = eLpNorm (fun x ↦ 2 * d x) p μ := (eLpNorm_const_mul_ennreal hd).symm
    _ ≤ eLpNorm (g + g ∘ R) p μ := by
      apply eLpNorm_mono_eNorm (hd.aemeasurable.const_mul (2 : ℝ≥0∞)).aestronglyMeasurable
      intro x
      simpa only [eNorm_eq_self, Pi.add_apply, Function.comp_apply, d, g, add_comm] using
        (hRdist x).trans (hf.edist_right_le () (R x) x)
    _ ≤ eLpNorm g p μ + eLpNorm (g ∘ R) p μ := eLpNorm_add_le hp
    _ = 2 * eLpNorm g p μ := by rw [hnorm, two_mul]

/-- Point reflection preserves the centered Lᵖ formula for any probability law invariant
under this reflection in a real normed affine space. -/
theorem sturmEDist_dirac_unit_of_measurePreserving_reflection {V X : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace X] [NormedAddTorsor V X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c : X}
    (hR : MeasurePreserving (AffineIsometryEquiv.pointReflection ℝ c) μ μ) :
    sturmEDist p μ (dirac ()) = eLpNorm (fun x ↦ edist c x) p μ := by
  apply sturmEDist_dirac_unit_of_measurePreserving hp hR
  intro x
  rw [edist_dist, edist_dist, AffineIsometryEquiv.dist_pointReflection_self_real,
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

end TauCeti
