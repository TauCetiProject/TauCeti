/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.CurvatureNorm
public import TauCeti.Geometry.Manifold.Riemannian.Cone.Gradient
public import TauCeti.Geometry.Manifold.Riemannian.Cone.Volume
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polar decomposition of the cone Jacobi quadratic form

The squared cone gradient contributes the radial and the link Dirichlet
energies. The Euclidean curvature potential is the spherical link
potential scaled by the inverse square radius. Integrating with cone
volume gives the polar expression in radial coordinates.
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Metric Module Set TauCeti
open scoped Bundle ContDiff Manifold

namespace TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} [Fact (finrank ℝ F = n + 1)] {k : ℕ∞ω}
  {f : M → sphere (0 : F) 1}

local notation "incl" => (((↑) : sphere (0 : F) 1 → F))
local notation "radialMeasure" =>
  Measure.comap (Subtype.val : radiusDomain → ℝ) (volume : Measure ℝ)

/-- The regular cone Jacobi integrand consists of the ordinary radial derivative squared
and the inverse-square weighted spherical link Jacobi integrand. -/
theorem jacobiIntegrand_parametrization_sphere
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (hf : ContMDiff I (𝓡 n) 2 f) {u : ℝ × M → ℝ} (p : radiusDomain × M)
    (hu : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ) u ((p.1 : ℝ), p.2)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      ⟨g.cone.toRiemannianMetric⟩
    ‖mgradient (𝓘(ℝ).prod I) (fun q : radiusDomain × M ↦ u (q.1, q.2)) p‖ ^ 2 -
        immersionSecondFundamentalFormNormSq (I := 𝓘(ℝ).prod I)
          (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization (incl ∘ f)) p *
          u (p.1, p.2) ^ 2 =
      deriv (fun r ↦ u (r, p.2)) (p.1 : ℝ) ^ 2 +
        ((p.1 : ℝ) ^ 2)⁻¹ *
          (‖mgradient I (fun y ↦ u (p.1, y)) p.2‖ ^ 2 -
            immersionSecondFundamentalFormNormSq (I := I)
              (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f p.2 *
              u (p.1, p.2) ^ 2) := by
  obtain ⟨r, x⟩ := p
  rw [g.norm_sq_mgradient_cone hu,
    immersionSecondFundamentalFormNormSq_parametrization_sphere g (r, x) (hf x),
    inv_pow]
  ring

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The cone Jacobi quadratic form is the radial Dirichlet energy plus the spherical link
Jacobi energy with the inverse-square radial weight. -/
theorem integral_jacobiIntegrand_parametrization_sphere
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (hf : ContMDiff I (𝓡 n) 2 f) (u : ℝ × M → ℝ)
    (hu : MDifferentiable (𝓘(ℝ).prod I) 𝓘(ℝ) u) {m : ℕ}
    (hd : finrank ℝ E = m + 2) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      ⟨g.cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × E)
        (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
    let ν := riemannianVolume I M
    let radial := fun p : ℝ × M ↦
      p.1 ^ (m + 2) * deriv (fun r ↦ u (r, p.2)) p.1 ^ 2
    let link := fun p : ℝ × M ↦
      p.1 ^ m * (‖mgradient I (fun y ↦ u (p.1, y)) p.2‖ ^ 2 -
        immersionSecondFundamentalFormNormSq (I := I)
          (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f p.2 * u (p.1, p.2) ^ 2)
    Integrable (fun p : radiusDomain × M ↦ radial (p.1, p.2)) (Measure.prod radialMeasure ν) →
    Integrable (fun p : radiusDomain × M ↦ link (p.1, p.2)) (Measure.prod radialMeasure ν) →
    (∫ p : radiusDomain × M,
      (‖mgradient (𝓘(ℝ).prod I) (fun q : radiusDomain × M ↦ u (q.1, q.2)) p‖ ^ 2 -
        immersionSecondFundamentalFormNormSq (I := 𝓘(ℝ).prod I)
          (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization (incl ∘ f)) p *
          u (p.1, p.2) ^ 2) ∂riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M)) =
      (∫ r in Ioi (0 : ℝ), ∫ x, radial (r, x) ∂ν) +
      (∫ r in Ioi (0 : ℝ), ∫ x, link (r, x) ∂ν) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    ⟨g.cone.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (ℝ × E)
      (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
  intro ν radial link hR hL
  have : SFinite ν := inferInstanceAs (SFinite (riemannianVolume I M))
  have h_restrict : SigmaFinite (volume.restrict (radiusDomain : Set ℝ)) := inferInstance
  rw [← map_comap_subtypeVal radiusDomain.isOpen.measurableSet] at h_restrict
  have : SigmaFinite radialMeasure :=
    SigmaFinite.of_map _ measurable_subtypeVal.aemeasurable h_restrict
  have h_density : Measurable (fun p : radiusDomain × M ↦
      ENNReal.ofReal ((p.1 : ℝ) ^ finrank ℝ E)) :=
    (((continuous_subtypeVal.comp continuous_fst).pow _).measurable).ennreal_ofReal
  rw [g.riemannianVolume_cone, integral_withDensity_eq_integral_toReal_smul h_density
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)) _]
  simp only [← coe_radiusDomain]
  have h_pos : MeasurableSet (radiusDomain : Set ℝ) := radiusDomain.isOpen.measurableSet
  have h_radial := (integral_prod _ hR).trans
    (integral_subtype_comap (μ := volume) h_pos (fun r ↦ ∫ x, radial (r, x) ∂ν))
  have h_link := (integral_prod _ hL).trans
    (integral_subtype_comap (μ := volume) h_pos (fun r ↦ ∫ x, link (r, x) ∂ν))
  refine Eq.trans ?_ (congrArg₂ (· + ·) h_radial h_link)
  rw [← integral_add hR hL]
  apply integral_congr_ae
  filter_upwards [] with p
  have h_weight : (p.1 : ℝ) ^ finrank ℝ E * ((p.1 : ℝ) ^ 2)⁻¹ = (p.1 : ℝ) ^ m := by
    rw [hd, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (coe_radiusDomain_pos p.1).ne'),
      mul_one]
  rw [jacobiIntegrand_parametrization_sphere g hf p (hu _), ENNReal.toReal_ofReal
    (pow_nonneg (coe_radiusDomain_pos p.1).le _), smul_eq_mul, mul_add, ← mul_assoc, h_weight, hd]

end TauCeti.Manifold.Cone
