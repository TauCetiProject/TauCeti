/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.MeasureTheory.Measure.Prod.WithDensity
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Probability.Independence.Map
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian factors of translation-invariant weights

A probability density obtained by multiplying a centred isotropic Gaussian density by a weight
invariant in a direction splits into a Gaussian factor in that direction and an independent factor
in its orthogonal complement. This is the measure-theoretic form of completing the square in the
orthogonal decomposition.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases* (background).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

private lemma normalized_gaussianWeight_prod {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ρ : ℝ} (hρ : 0 < ρ) {u : F} (hu : ‖u‖ = 1) {Φ : F → ℝ≥0∞}
    (hΦm : AEMeasurable Φ volume) (hΦ : ∀ (x : F) (t : ℝ), Φ (x + t • u) = Φ x)
    (hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂volume ≠ 0)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂volume ≠ ∞) :
    let K : Submodule ℝ F := (ℝ ∙ u)ᗮ
    let σ : ℝ := Real.sqrt ρ⁻¹
    let T : (ℝ × K) ≃L[ℝ] F :=
      (ContinuousLinearEquiv.prodComm ℝ ℝ K).trans (orthogonalLineEquiv u hu)
    let G₁ : Measure ℝ := (gaussianReal 0 1).map (σ * ·)
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x
      ∂volume)⁻¹ • volume.withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)
    let Q : Measure K := (∫⁻ y : K, ENNReal.ofReal (Real.exp (-(ρ * ‖y‖ ^ 2 / 2))) *
      Φ (y : F) ∂volume)⁻¹ • volume.withDensity
        (fun y : K ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖y‖ ^ 2 / 2))) * Φ (y : F))
    IsProbabilityMeasure Q ∧ P = (G₁.prod Q).map T := by
  intro K σ T G₁ P Q
  let G : Measure F := (stdGaussian F).map (σ • ·)
  let G₂ : Measure K := (stdGaussian K).map (σ • ·)
  have hT (p : ℝ × K) : T p = p.1 • u + (p.2 : F) :=
    (orthogonalLineEquiv_apply u hu p.2 p.1).trans (add_comm _ _)
  have hG : G = (G₁.prod G₂).map T := by
    simpa only [← hT] using
      (TauCeti.Probability.map_smul_add_prod_map_smul_stdGaussian hu σ).symm
  have hΦG : AEMeasurable Φ G := hΦm.mono_ac (by
    rw [show G = _ from TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm F
      (Real.sqrt_ne_zero'.2 (inv_pos.2 hρ))]
    exact withDensity_absolutelyContinuous _ _)
  have hΦT : AEMeasurable (fun p ↦ Φ (T p)) (G₁.prod G₂) :=
    (hG ▸ hΦG).comp_measurable T.continuous.measurable
  have hP := TauCeti.Probability.normalized_withDensity_map_sqrt_inv_smul_stdGaussian (Φ := Φ) hρ
  have hnorm := TauCeti.Probability.lintegral_map_sqrt_inv_smul_stdGaussian (Φ := Φ) hρ
  let C : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ F : ℝ) / 2)
  change P = (∫⁻ x, Φ x ∂G)⁻¹ • G.withDensity Φ at hP
  change (∫⁻ x, Φ x ∂G) = ENNReal.ofReal C * ∫⁻ x,
    ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂volume at hnorm
  have hweight (p : ℝ × K) : Φ (T p) = Φ (p.2 : F) := by
    simpa [hT, add_comm] using hΦ (p.2 : F) p.1
  have hΦ₂ : AEMeasurable (fun y : K ↦ Φ (y : F)) G₂ := by
    simpa [hweight, lintegral_const, measure_univ] using hΦT.lintegral_prod_left'
  have hZG' : ∫⁻ x, Φ x ∂G = ∫⁻ p, Φ (T p) ∂(G₁.prod G₂) :=
    hG.symm ▸ lintegral_map' (hG ▸ hΦG) T.continuous.aemeasurable
  have hZG : ∫⁻ x, Φ x ∂G = ∫⁻ y, Φ (y : F) ∂G₂ := by
    rw [hZG']; simp_rw [hweight]
    exact measurePreserving_snd.lintegral_comp' hΦ₂
  have hZG0 : ∫⁻ x, Φ x ∂G ≠ 0 :=
    hnorm.symm ▸ mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hZ0
  have hZGtop : ∫⁻ x, Φ x ∂G ≠ ∞ :=
    hnorm.symm ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ
  let R : Measure K := (∫⁻ y, Φ (y : F) ∂G₂)⁻¹ •
    G₂.withDensity (fun y ↦ Φ (y : F))
  let _ : IsProbabilityMeasure R := ⟨by
    simpa only [R, smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul] using
      ENNReal.inv_mul_cancel (hZG ▸ hZG0) (hZG ▸ hZGtop)⟩
  have hQ : Q = R :=
    TauCeti.Probability.normalized_withDensity_map_sqrt_inv_smul_stdGaussian hρ
  rw [hQ]
  refine ⟨inferInstance, ?_⟩
  rw [hP, show R = _ from rfl, ← Measure.normalized_withDensity_prod_right G₁ G₂ hΦ₂,
    Measure.map_smul _ T.continuous.aemeasurable]
  simp_rw [← hweight]
  rw [← hZG', hG]
  congr 1
  exact (T.toHomeomorph.measurableEmbedding.map_withDensity_comp Φ (μ := G₁.prod G₂)).symm

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- **Product law of an almost-everywhere measurable, translation-invariant Gaussian weight.**
The transverse law has density proportional to `exp (-ρ ‖y‖² / 2) Φ(y)` on the orthogonal
complement of `u`.
The original law is the image of its product with `N(0, ρ⁻¹)` under orthogonal addition. -/
theorem gaussianFactor_prod_of_invariant {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ₀ : Measure F)
    [μ₀.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) {u : F} (hu : ‖u‖ = 1) {Φ : F → ℝ≥0∞}
    (hΦm : AEMeasurable Φ μ₀) (hΦ : ∀ (x : F) (t : ℝ), Φ (x + t • u) = Φ x)
    (hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ 0)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ ∞) :
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀)⁻¹ •
      μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)
    let K : Submodule ℝ F := (ℝ ∙ u)ᗮ
    let Q : Measure K := (∫⁻ y : K, ENNReal.ofReal (Real.exp (-(ρ * ‖y‖ ^ 2 / 2))) *
      Φ (y : F) ∂volume)⁻¹ • volume.withDensity
        (fun y : K ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖y‖ ^ 2 / 2))) * Φ (y : F))
    IsProbabilityMeasure Q ∧ P = ((gaussianReal 0 (Real.toNNReal ρ⁻¹)).prod Q).map
      ((ContinuousLinearEquiv.prodComm ℝ ℝ K).trans (orthogonalLineEquiv u hu)) := by
  let c : ℝ≥0∞ := μ₀.addHaarScalarFactor (volume : Measure F)
  have hc0 : c ≠ 0 := by
    simpa [c] using
      (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ₀ (volume : Measure F)).ne'
  have hc : c ≠ ∞ := by
    exact ENNReal.coe_ne_top
  have hμ : μ₀ = c • (volume : Measure F) :=
    Measure.isAddLeftInvariant_eq_smul μ₀ (volume : Measure F)
  have hZv0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x
      ∂(volume : Measure F) ≠ 0 := by
    intro h
    apply hZ0
    rw [hμ, lintegral_smul_measure, h, smul_zero]
  have hZvtop : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x
      ∂(volume : Measure F) ≠ ∞ := by
    intro h
    apply hZ
    rw [hμ, lintegral_smul_measure, h, smul_eq_mul, ENNReal.mul_top hc0]
  have hΦv : AEMeasurable Φ volume :=
    (aemeasurable_smul_measure_iff hc0).1 (hμ ▸ hΦm)
  have h := normalized_gaussianWeight_prod hρ hu hΦv hΦ hZv0 hZvtop
  have hG₁ : (gaussianReal 0 1).map (Real.sqrt ρ⁻¹ * ·) =
      gaussianReal 0 (Real.toNNReal ρ⁻¹) :=
    TauCeti.Probability.gaussianReal_zero_one_map_const_mul _ (by
      rw [Real.sq_sqrt (inv_nonneg.2 hρ.le), Real.coe_toNNReal _ (inv_nonneg.2 hρ.le)])
  dsimp only at h ⊢
  rw [hG₁] at h
  rw [hμ, Measure.normalized_withDensity_smul_measure (volume : Measure F) _ hc0 hc]
  exact h

/-- **Gaussian factor of a translation-invariant weight.** If `Φ` is almost everywhere measurable
and invariant in the unit direction `u`, its normalized Gaussian weight has law `N(0, ρ⁻¹)`,
independently of the orthogonal residual. -/
theorem gaussianFactor_of_invariant {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ₀ : Measure F)
    [μ₀.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) {u : F} (hu : ‖u‖ = 1) {Φ : F → ℝ≥0∞}
    (hΦm : AEMeasurable Φ μ₀) (hΦ : ∀ (x : F) (t : ℝ), Φ (x + t • u) = Φ x)
    (hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ 0)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ ∞) :
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀)⁻¹ •
      μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)
    P.map (fun x ↦ inner ℝ x u) = gaussianReal 0 (Real.toNNReal ρ⁻¹) ∧
      IndepFun (fun x ↦ inner ℝ x u) (fun x ↦ x - inner ℝ x u • u) P := by
  obtain ⟨hQ, hPmap⟩ := μ₀.gaussianFactor_prod_of_invariant hρ hu hΦm hΦ hZ0 hZ
  let _ := hQ
  let T : (ℝ × (ℝ ∙ u)ᗮ) ≃L[ℝ] F :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ (ℝ ∙ u)ᗮ).trans (orthogonalLineEquiv u hu)
  have hT (p : ℝ × (ℝ ∙ u)ᗮ) : T p = (p.2 : F) + p.1 • u :=
    orthogonalLineEquiv_apply u hu p.2 p.1
  have hinner (p : ℝ × (ℝ ∙ u)ᗮ) : inner ℝ (T p) u = p.1 := by
    rw [hT, real_inner_comm, inner_add_smul u hu]
  have hcoord : (fun x ↦ inner ℝ x u) ∘ T = Prod.fst := funext hinner
  have hres : (fun x ↦ x - inner ℝ x u • u) ∘ T = fun p ↦ (p.2 : F) := by
    funext p
    rw [Function.comp_apply, hinner, hT, add_sub_cancel_right]
  dsimp only
  constructor
  · rw [hPmap, Measure.map_map (by fun_prop) (by fun_prop),
      hcoord, Measure.map_fst_prod, measure_univ, one_smul]
  · rw [hPmap, indepFun_map_iff_comp (by fun_prop) (by fun_prop) (by fun_prop), hcoord, hres]
    exact indepFun_prod measurable_id measurable_subtypeVal

end MeasureTheory.Measure
