/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.Volume
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Inverse-square weighted cone mass

Integrating the inverse-square weighted function against cone volume
gives the polar volume integral with radial exponent lowered by two.
For the square of a test function, this is the mass in the Hardy
stability inequality.
-/

public noncomputable section

open Bundle MeasureTheory Module Set TauCeti
open scoped Bundle ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {k : ℕ∞ω}

local notation "radialMeasure" =>
  Measure.comap (Subtype.val : radiusDomain → ℝ) (volume : Measure ℝ)

/-- Integrating against cone volume with an inverse-square weight gives the product volume in
polar coordinates with radial exponent lowered by two. -/
theorem integral_inv_sq_smul_riemannianVolume_cone
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (u : ℝ × M → ℝ) {m : ℕ} (hd : finrank ℝ E = m + 2) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      ⟨g.cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × E)
        (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
    let ν := riemannianVolume I M
    Integrable (fun q : radiusDomain × M ↦ (q.1 : ℝ) ^ m * u (q.1, q.2))
      (Measure.prod radialMeasure ν) →
    (∫ q : radiusDomain × M,
      ((q.1 : ℝ) ^ 2)⁻¹ * u (q.1, q.2) ∂riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M)) =
      ∫ r in Ioi (0 : ℝ), r ^ m * ∫ x, u (r, x) ∂ν := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    ⟨g.cone.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (ℝ × E)
      (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
  intro ν hU
  have : SFinite ν := inferInstanceAs (SFinite (riemannianVolume I M))
  have h_pos : MeasurableSet (radiusDomain : Set ℝ) := radiusDomain.isOpen.measurableSet
  have h_restrict : SigmaFinite (volume.restrict (radiusDomain : Set ℝ)) := inferInstance
  rw [← map_comap_subtypeVal h_pos] at h_restrict
  have : SigmaFinite radialMeasure :=
    SigmaFinite.of_map _ measurable_subtypeVal.aemeasurable h_restrict
  have h_density : Measurable (fun p : radiusDomain × M ↦
      ENNReal.ofReal ((p.1 : ℝ) ^ finrank ℝ E)) :=
    (((continuous_subtypeVal.comp continuous_fst).pow _).measurable).ennreal_ofReal
  rw [g.riemannianVolume_cone, integral_withDensity_eq_integral_toReal_smul h_density
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)) _]
  have h_integral := (integral_prod _ hU).trans
    (integral_subtype_comap (μ := volume) h_pos (fun r ↦ ∫ x, r ^ m * u (r, x) ∂ν))
  simp only [integral_const_mul, coe_radiusDomain] at h_integral
  refine Eq.trans ?_ h_integral
  apply integral_congr_ae
  filter_upwards [] with p
  have h_weight : (p.1 : ℝ) ^ finrank ℝ E * ((p.1 : ℝ) ^ 2)⁻¹ = (p.1 : ℝ) ^ m := by
    rw [hd, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (coe_radiusDomain_pos p.1).ne'),
      mul_one]
  rw [ENNReal.toReal_ofReal (pow_nonneg (coe_radiusDomain_pos p.1).le _), smul_eq_mul,
    ← mul_assoc, h_weight]

end Bundle.ContMDiffRiemannianMetric
