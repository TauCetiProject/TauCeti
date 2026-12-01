/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm
public import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm.Mass
import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm.Integrability
import TauCeti.Analysis.PDE.ConePolarStability
import TauCeti.Geometry.Manifold.Cone.AmbientTest
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Topology.Algebra.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Geometric Hardy–Rayleigh bound for the cone Jacobi form

For a regular cone over a spherical link, a lower bound on the link
Jacobi form and the sharp radial Hardy constant bound the cone Jacobi
form below against its inverse-square weighted mass. The compact support
of the regular cone profile supplies integrability of these terms and,
for a profile extended by zero, compact support of each radial slice.
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Metric Module Set TauCeti
open scoped Bundle ContDiff Manifold Topology

namespace TauCeti.Manifold.Cone


variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} [Fact (finrank ℝ F = n + 1)] {k : ℕ∞ω}
  {f : M → sphere (0 : F) 1}

local notation "incl" => (((↑) : sphere (0 : F) 1 → F))

/-- The geometric cone stability inequality combines the link Rayleigh bound with the radial
Hardy constant for the inverse-square weighted cone mass. -/
theorem coneJacobi_lower_bound
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (hf : ContMDiff I (𝓡 n) 2 f) (u : ℝ × M → ℝ)
    (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u)
    (hc : HasCompactSupport (fun p : radiusDomain × M ↦ u (p.1, p.2)))
    (hzero : ∀ (r : ℝ), r ≤ 0 → ∀ x : M, u (r, x) = 0)
    {m : ℕ} (hd : finrank ℝ E = m + 2) (c : ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      ⟨g.cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × E)
        (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
    let ν := riemannianVolume I M
    let V := immersionSecondFundamentalFormNormSq (I := I)
      (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f
    let Q := fun φ : M → ℝ ↦ ∫ x, ‖mgradient I φ x‖ ^ 2 - V x * φ x ^ 2 ∂ν
    Continuous V →
    (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      c * (∫ x, u (r, x) ^ 2 ∂ν) ≤ Q (fun x ↦ u (r, x))) →
    (c + ((m + 1 : ℝ) / 2) ^ 2) *
      (∫ p : radiusDomain × M, ((p.1 : ℝ) ^ 2)⁻¹ * u (p.1, p.2) ^ 2
        ∂riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M)) ≤
      ∫ p : radiusDomain × M,
      (‖mgradient (𝓘(ℝ).prod I) (fun q : radiusDomain × M ↦ u (q.1, q.2)) p‖ ^ 2 -
        immersionSecondFundamentalFormNormSq (I := 𝓘(ℝ).prod I)
          (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization (incl ∘ f)) p *
          u (p.1, p.2) ^ 2) ∂riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    ⟨g.cone.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (ℝ × E)
      (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
  intro ν V Q hV hRay
  have : SFinite ν := inferInstanceAs (SFinite (riemannianVolume I M))
  have : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_riemannianVolume
  have hM := integrable_radial_weight_mul_sq ν hu.continuous hc m
  have hdif := hu.mdifferentiable one_ne_zero
  obtain ⟨hR, hL⟩ := g.integrable_conePolarTerms_of_hasCompactSupport hV hu hc m
  let R : ℝ × M → ℝ := fun p ↦ p.1 ^ (m + 2) * deriv (fun r ↦ u (r, p.2)) p.1 ^ 2
  let L : ℝ × M → ℝ := fun p ↦ p.1 ^ m *
    (‖mgradient I (fun x ↦ u (p.1, x)) p.2‖ ^ 2 - V p.2 * u p ^ 2)
  have hR' := (integrable_comap_radius_prod_iff ν R).mp hR
  have hL' := (integrable_comap_radius_prod_iff ν L).mp hL
  have h_q : IntegrableOn (fun r ↦ r ^ m * Q (fun x ↦ u (r, x))) (Ioi (0 : ℝ)) := by
    have h_int := hL'.integral_prod_left
    simp only [L, integral_const_mul] at h_int
    exact h_int
  have h_reg : ∀ᵐ x ∂ν, ContDiff ℝ 1 (fun r ↦ u (r, x)) ∧ HasCompactSupport (fun r ↦ u (r, x)) := by
    filter_upwards [] with x
    exact ⟨(hu.comp (contMDiff_id.prodMk (contMDiff_const (c := x)))).contDiff,
      hasCompactSupport_radialSlice_of_zero_nonpos hc hzero x⟩
  have h_bound := conePolarEnergy_lower_bound ν Q m (fun r x ↦ u (r, x)) c h_reg hM hR' h_q hRay
  rw [g.integral_inv_sq_smul_riemannianVolume_cone (fun p ↦ u p ^ 2) hd
      ((integrable_comap_radius_prod_iff ν _).mpr hM),
    integral_jacobiIntegrand_parametrization_sphere g hf u hdif hd hR hL]
  simpa only [conePolarMass_def, conePolarEnergy_def, integral_const_mul, Q] using h_bound

/-- The geometric cone lower bound holds for a compactly supported full radial profile,
including profiles nonzero at the vertex. -/
theorem coneJacobi_lower_bound_of_hasCompactSupport
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (hf : ContMDiff I (𝓡 n) 2 f) (u : ℝ × M → ℝ)
    (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u)
    (hc : HasCompactSupport u)
    {m : ℕ} (hd : finrank ℝ E = m + 2) (c : ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      ⟨g.cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × E)
        (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
    let ν := riemannianVolume I M
    let V := immersionSecondFundamentalFormNormSq (I := I)
      (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f
    let Q := fun φ : M → ℝ ↦ ∫ x, ‖mgradient I φ x‖ ^ 2 - V x * φ x ^ 2 ∂ν
    Continuous V →
    (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      c * (∫ x, u (r, x) ^ 2 ∂ν) ≤ Q (fun x ↦ u (r, x))) →
    (c + ((m + 1 : ℝ) / 2) ^ 2) *
      (∫ p : radiusDomain × M, ((p.1 : ℝ) ^ 2)⁻¹ * u (p.1, p.2) ^ 2
        ∂riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M)) ≤
      ∫ p : radiusDomain × M,
      (‖mgradient (𝓘(ℝ).prod I) (fun q : radiusDomain × M ↦ u (q.1, q.2)) p‖ ^ 2 -
        immersionSecondFundamentalFormNormSq (I := 𝓘(ℝ).prod I)
          (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization (incl ∘ f)) p *
          u (p.1, p.2) ^ 2) ∂riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    ⟨g.cone.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (ℝ × E)
      (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
  intro ν V Q hV hRay
  have : SFinite ν := inferInstanceAs (SFinite (riemannianVolume I M))
  obtain ⟨hR, hL, hM⟩ := g.integrable_fullConePolarTerms_of_hasCompactSupport hV hu hc m
  have hrestrict {f : ℝ × M → ℝ} (hf : Integrable f ((volume : Measure ℝ).prod ν)) :
      Integrable f ((volume.restrict (Ioi (0 : ℝ))).prod ν) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hf.restrict
  have hM := hrestrict hM
  have hR' := hrestrict hR
  have hL' := hrestrict hL
  let L : ℝ × M → ℝ := fun p ↦ p.1 ^ m *
    (‖mgradient I (fun x ↦ u (p.1, x)) p.2‖ ^ 2 - V p.2 * u p ^ 2)
  have hL'' := (integrable_comap_radius_prod_iff ν L).mpr hL'
  have hR'' := (integrable_comap_radius_prod_iff ν
    (fun p ↦ p.1 ^ (m + 2) * deriv (fun r ↦ u (r, p.2)) p.1 ^ 2)).mpr hR'
  have hdif := hu.mdifferentiable one_ne_zero
  have h_q : IntegrableOn (fun r ↦ r ^ m * Q (fun x ↦ u (r, x))) (Ioi (0 : ℝ)) := by
    have h_int := hL'.integral_prod_left
    simp only [integral_const_mul] at h_int
    exact h_int
  have h_reg : ∀ᵐ x ∂ν, ContDiff ℝ 1 (fun r ↦ u (r, x)) ∧ HasCompactSupport (fun r ↦ u (r, x)) := by
    filter_upwards [] with x
    exact ⟨(hu.comp (contMDiff_id.prodMk (contMDiff_const (c := x)))).contDiff,
      hc.comp_prodMk_left x⟩
  have h_bound := conePolarEnergy_lower_bound ν Q m (fun r x ↦ u (r, x)) c h_reg hM hR' h_q hRay
  rw [g.integral_inv_sq_smul_riemannianVolume_cone (fun p ↦ u p ^ 2) hd
      ((integrable_comap_radius_prod_iff ν _).mpr hM),
    integral_jacobiIntegrand_parametrization_sphere g hf u hdif hd hR'' hL'']
  simpa only [conePolarMass_def, conePolarEnergy_def, integral_const_mul, Q] using h_bound

/-- A nonzero compactly supported link test with Rayleigh value `c_link` produces regular
cone tests with Rayleigh value arbitrarily close from above to `c_link` plus the Hardy constant. -/
theorem exists_coneJacobi_lt_of_linkRayleigh
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (hf : ContMDiff I (𝓡 n) 2 f) (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ) {m : ℕ} (hd : finrank ℝ E = m + 2) {c_link c : ℝ}
    (hc : c_link + ((m + 1 : ℝ) / 2) ^ 2 < c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      ⟨g.cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × E)
        (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
    let ν := riemannianVolume I M
    let V := immersionSecondFundamentalFormNormSq (I := I)
      (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f
    let Q := fun φ : M → ℝ ↦ ∫ x, ‖mgradient I φ x‖ ^ 2 - V x * φ x ^ 2 ∂ν
    Continuous V →
    (0 < ∫ x, ψ x ^ 2 ∂ν) →
    Q ψ = c_link * (∫ x, ψ x ^ 2 ∂ν) →
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      (∃ ε > 0, EqOn a 0 (Iio ε)) ∧
      (∫ p : radiusDomain × M,
        (‖mgradient (𝓘(ℝ).prod I) (fun q : radiusDomain × M ↦ a q.1 * ψ q.2) p‖ ^ 2 -
          immersionSecondFundamentalFormNormSq (I := 𝓘(ℝ).prod I)
            (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization (incl ∘ f)) p *
            (a p.1 * ψ p.2) ^ 2) ∂riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M)) <
        c * ∫ p : radiusDomain × M, ((p.1 : ℝ) ^ 2)⁻¹ * (a p.1 * ψ p.2) ^ 2
          ∂riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    ⟨g.cone.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (ℝ × E)
      (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
  intro ν V Q hV hmass hQ
  have : SFinite ν := inferInstanceAs (SFinite (riemannianVolume I M))
  have : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_riemannianVolume
  have hscale (c : ℝ) : Q (fun x ↦ c * ψ x) = c ^ 2 * (c_link * ∫ x, ψ x ^ 2 ∂ν) := by
    rw [← hQ]
    -- Express pointwise multiplication as scalar multiplication to apply gradient linearity.
    change Q (c • ψ) = c ^ 2 * Q ψ
    simp only [Q, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [mgradient_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, smul_eq_mul,
      mul_pow, sq_abs]
    ring
  obtain ⟨a, ha, hac, ⟨ε, hε, h0⟩, hlt⟩ := exists_conePolarEnergy_lt ν Q m ψ hmass hscale hc
  refine ⟨a, ha, hac, ⟨ε, hε, h0⟩, ?_⟩
  let u : ℝ × M → ℝ := fun p ↦ a p.1 * ψ p.2
  have hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u :=
    ((ha.of_le (by simp)).contMDiff.comp contMDiff_fst).mul (hψ.comp contMDiff_snd)
  have hu_c : HasCompactSupport (fun p : radiusDomain × M ↦ u (p.1, p.2)) :=
    hasCompactSupport_radial_mul_link hac hε h0 hψc
  obtain ⟨hR, hL⟩ := g.integrable_conePolarTerms_of_hasCompactSupport hV hu hu_c m
  have hM := integrable_radial_weight_mul_sq ν hu.continuous hu_c m
  rw [g.integral_inv_sq_smul_riemannianVolume_cone (fun p ↦ u p ^ 2) hd
      ((integrable_comap_radius_prod_iff ν _).mpr hM),
    integral_jacobiIntegrand_parametrization_sphere g hf u
      (hu.mdifferentiable one_ne_zero) hd hR hL]
  simpa only [conePolarMass_def, conePolarEnergy_def, integral_const_mul, Q, u] using hlt

end TauCeti.Manifold.Cone
