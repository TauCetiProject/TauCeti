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

For a probability law `μ` and `1 ≤ p`, suppose a measure-preserving self-map moves almost every
point at least twice its distance to `c`. Then the Sturm distance from `μ` to the one-point law
equals the Lᵖ seminorm of `edist c ·`
(`sturmEDist_dirac_unit_of_measurePreserving_of_two_mul_edist_le`). In a real normed affine space,
point reflection satisfies this displacement bound
(`sturmEDist_dirac_unit_of_measurePreserving_pointReflection`).

See K.-T. Sturm, *On the geometry of metric measure spaces I*, Lemma 3.5(i), for the
quadratic distance-to-a-point characterization by metric variance.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace TauCeti

/-- For a probability law and `1 ≤ p`, if a measure-preserving self-map moves almost every point
at least twice its distance from `c`, the Sturm distance to a singleton is the Lᵖ seminorm about
`c`. -/
theorem sturmEDist_dirac_unit_of_measurePreserving_of_two_mul_edist_le {X : Type*}
    [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c : X} {R : X → X} (hR : MeasurePreserving R μ μ)
    (hRdist : ∀ᵐ x ∂μ, 2 * edist c x ≤ edist (R x) x) :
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
      apply eLpNorm_mono_eNorm_ae (hd.aemeasurable.const_mul (2 : ℝ≥0∞)).aestronglyMeasurable
      filter_upwards [hRdist] with x hx
      simpa only [eNorm_eq_self, Pi.add_apply, Function.comp_apply, d, g, add_comm] using
        hx.trans (hf.edist_right_le () (R x) x)
    _ ≤ eLpNorm g p μ + eLpNorm (g ∘ R) p μ := eLpNorm_add_le hp
    _ = 2 * eLpNorm g p μ := by rw [hnorm, two_mul]

/-- For `1 ≤ p`, if point reflection preserves a probability law in a real normed affine space,
its Sturm distance to a singleton equals the extended Lᵖ seminorm of distance to the center. -/
theorem sturmEDist_dirac_unit_of_measurePreserving_pointReflection {V X : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace X] [NormedAddTorsor V X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c : X}
    (hR : MeasurePreserving (AffineIsometryEquiv.pointReflection ℝ c) μ μ) :
    sturmEDist p μ (dirac ()) = eLpNorm (fun x ↦ edist c x) p μ := by
  apply sturmEDist_dirac_unit_of_measurePreserving_of_two_mul_edist_le hp hR
  apply Filter.Eventually.of_forall
  intro x
  rw [edist_dist, edist_dist, AffineIsometryEquiv.dist_pointReflection_self_real,
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

end TauCeti
