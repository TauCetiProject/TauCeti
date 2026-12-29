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

private lemma gaussian_smul_decomposition {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ρ : ℝ} (hρ : 0 < ρ) {u : F} (hu : ‖u‖ = 1) :
    let K : Submodule ℝ F := (ℝ ∙ u)ᗮ
    let σ : ℝ := Real.sqrt ρ⁻¹
    let T : (ℝ × K) ≃L[ℝ] F :=
      (ContinuousLinearEquiv.prodComm ℝ ℝ K).trans (orthogonalLineEquiv u hu)
    let G : Measure F := (stdGaussian F).map (σ • ·)
    let G₁ : Measure ℝ := (gaussianReal 0 1).map (σ * ·)
    let G₂ : Measure K := (stdGaussian K).map (σ • ·)
    G = (G₁.prod G₂).map T ∧ G₁ = gaussianReal 0 (Real.toNNReal ρ⁻¹) ∧
      ∀ p, T p = p.1 • u + (p.2 : F) := by
  let K : Submodule ℝ F := (ℝ ∙ u)ᗮ
  let σ : ℝ := Real.sqrt ρ⁻¹
  have hσsq : σ ^ 2 = ρ⁻¹ := Real.sq_sqrt (inv_nonneg.2 hρ.le)
  let T : (ℝ × K) ≃L[ℝ] F :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ K).trans (orthogonalLineEquiv u hu)
  have hT (p : ℝ × K) : T p = p.1 • u + (p.2 : F) := by
    simp only [T, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodComm_apply,
      Prod.swap]
    rw [orthogonalLineEquiv_apply, add_comm]
  let G : Measure F := (stdGaussian F).map (σ • ·)
  let G₁ : Measure ℝ := (gaussianReal 0 1).map (σ * ·)
  let G₂ : Measure K := (stdGaussian K).map (σ • ·)
  have hG₁ : G₁ = gaussianReal 0 (Real.toNNReal ρ⁻¹) := by
    simp only [G₁]
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero]
    congr 1
    apply NNReal.coe_inj.mp
    simp [hσsq, Real.toNNReal_of_nonneg (inv_nonneg.2 hρ.le)]
  have hG : G = (G₁.prod G₂).map T := by
    simp only [G, G₁, G₂]
    rw [← TauCeti.Probability.map_smul_add_prod_stdGaussian hu,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    simp [hT, smul_add, smul_smul]
  exact ⟨hG, hG₁, hT⟩

private lemma normalized_gaussianWeight {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ρ : ℝ} (hρ : 0 < ρ) {Φ : F → ℝ≥0∞} (hΦm : Measurable Φ) :
    let σ : ℝ := Real.sqrt ρ⁻¹
    let G : Measure F := (stdGaussian F).map (σ • ·)
    let C : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ F : ℝ) / 2)
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x
      ∂volume)⁻¹ • volume.withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)
    P = (∫⁻ x, Φ x ∂G)⁻¹ • G.withDensity Φ ∧
      G.withDensity Φ = ENNReal.ofReal C • volume.withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x) := by
  let σ : ℝ := Real.sqrt ρ⁻¹
  have hσ : 0 < σ := Real.sqrt_pos.2 (inv_pos.2 hρ)
  have hσsq : σ ^ 2 = ρ⁻¹ := Real.sq_sqrt (inv_nonneg.2 hρ.le)
  let G : Measure F := (stdGaussian F).map (σ • ·)
  let C : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ F : ℝ) / 2)
  have hC : 0 < C := by positivity
  have hexp (x : F) : -‖x‖ ^ 2 / (2 * σ ^ 2) = -(ρ * ‖x‖ ^ 2 / 2) := by
    rw [hσsq]
    field_simp
  have hGdens : G = volume.withDensity
      (fun x ↦ ENNReal.ofReal (C * Real.exp (-(ρ * ‖x‖ ^ 2 / 2)))) := by
    simp only [G, C]
    rw [TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm F hσ.ne']
    apply withDensity_congr_ae (μ := (volume : Measure F))
    filter_upwards with x
    rw [hexp]
  have hGwith : G.withDensity Φ = ENNReal.ofReal C • volume.withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x) := by
    rw [hGdens, ← withDensity_mul volume (by fun_prop) hΦm]
    calc
      volume.withDensity (fun x ↦ ENNReal.ofReal (C * Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x) =
          volume.withDensity (fun x ↦ ENNReal.ofReal C *
            (ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)) := by
              congr 1
              funext x
              rw [← mul_assoc, ENNReal.ofReal_mul hC.le]
      _ = volume.withDensity (ENNReal.ofReal C •
          (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)) := by
        congr 1
      _ = _ := withDensity_smul _ (by fun_prop)
  have hP : (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x
      ∂volume)⁻¹ • volume.withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x) =
      (∫⁻ x, Φ x ∂G)⁻¹ • G.withDensity Φ := by
    have hGwith' : G.withDensity Φ = (ENNReal.ofReal C • volume).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x) :=
      hGwith.trans (withDensity_smul_measure _ _).symm
    have hnorm : ∫⁻ x, Φ x ∂G = ∫⁻ x,
        ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x
        ∂(ENNReal.ofReal C • volume) := by
      have h := congrArg (fun μ : Measure F ↦ μ Set.univ) hGwith'
      simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
    rw [hGwith', hnorm]
    exact (Measure.normalized_withDensity_smul_measure volume _
      (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top).symm
  exact ⟨hP, hGwith⟩

private lemma normalized_gaussianWeight_prod {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ρ : ℝ} (hρ : 0 < ρ) {u : F} (hu : ‖u‖ = 1) {Φ : F → ℝ≥0∞}
    (hΦm : Measurable Φ) (hΦ : ∀ (x : F) (t : ℝ), Φ (x + t • u) = Φ x)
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
  obtain ⟨hG, -, hT⟩ := gaussian_smul_decomposition hρ hu
  obtain ⟨hP, hGwith⟩ := normalized_gaussianWeight hρ hΦm
  let C : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ F : ℝ) / 2)
  -- Keep the named decomposition folded; the helper conclusions are definitionally equal.
  change G = (G₁.prod G₂).map T at hG
  change ∀ p, T p = p.1 • u + (p.2 : F) at hT
  change P = (∫⁻ x, Φ x ∂G)⁻¹ • G.withDensity Φ at hP
  change G.withDensity Φ = ENNReal.ofReal C • volume.withDensity (fun x ↦
    ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x) at hGwith
  have hweight (p : ℝ × K) : Φ (T p) = Φ (p.2 : F) := by
    simpa [hT, add_comm] using hΦ (p.2 : F) p.1
  have hZG' : ∫⁻ x, Φ x ∂G = ∫⁻ p, Φ (T p) ∂(G₁.prod G₂) := by
    rw [hG, lintegral_map hΦm T.continuous.measurable]
  have hZG : ∫⁻ x, Φ x ∂G = ∫⁻ y, Φ (y : F) ∂G₂ := by
    rw [hZG']; simp_rw [hweight]
    rw [lintegral_prod (fun p : ℝ × K ↦ Φ (p.2 : F)) (by fun_prop)]
    simp
  have hZG0 : ∫⁻ x, Φ x ∂G ≠ 0 := by
    rw [← setLIntegral_univ, ← withDensity_apply Φ MeasurableSet.univ, hGwith, smul_apply,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hZ0
  have hZGtop : ∫⁻ x, Φ x ∂G ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply Φ MeasurableSet.univ, hGwith, smul_apply,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ
  let R : Measure K := (∫⁻ y, Φ (y : F) ∂G₂)⁻¹ •
    G₂.withDensity (fun y ↦ Φ (y : F))
  let _ : IsProbabilityMeasure R := ⟨by
    simpa only [R, smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul] using
      ENNReal.inv_mul_cancel (hZG ▸ hZG0) (hZG ▸ hZGtop)⟩
  have hmapdensity : ((G₁.prod G₂).withDensity (fun p ↦ Φ (T p))).map T =
      G.withDensity Φ := by
    rw [hG]
    exact T.toHomeomorph.measurableEmbedding.map_withDensity_comp Φ
  have hPmap : P = (G₁.prod R).map T := by
    rw [hP]; simp only [R]
    rw [← Measure.normalized_withDensity_prod_right G₁ G₂ (by fun_prop),
      Measure.map_smul _ T.continuous.aemeasurable]
    simp_rw [← hweight]
    rw [hmapdensity, hZG']
  have hQ : Q = R := (normalized_gaussianWeight hρ (hΦm.comp measurable_subtypeVal)).1
  constructor
  · rw [hQ]; infer_instance
  · simpa only [hQ] using hPmap

private lemma coordinates_gaussian_smul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u : F} (hu : ‖u‖ = 1) :
    let K : Submodule ℝ F := (ℝ ∙ u)ᗮ
    let T : (ℝ × K) ≃L[ℝ] F :=
      (ContinuousLinearEquiv.prodComm ℝ ℝ K).trans (orthogonalLineEquiv u hu)
    ((fun x ↦ inner ℝ x u) ∘ T = Prod.fst) ∧
      ((fun x ↦ x - inner ℝ x u • u) ∘ T = fun p : ℝ × K ↦ (p.2 : F)) := by
  intro K T
  constructor
  · funext p
    have h := orthogonalLineEquiv_symm_snd u hu (T p)
    simpa [T, real_inner_comm] using h.symm
  · funext p
    have h := orthogonalLineEquiv_symm_fst u hu (T p)
    simpa [T, real_inner_comm] using h.symm

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- **Product law of a translation-invariant Gaussian weight.** The transverse law has the
explicit normalized density `exp (-ρ ‖y‖² / 2) Φ(y)` on the orthogonal complement of `u`.
The original law is the image of its product with `N(0, ρ⁻¹)` under orthogonal addition. -/
theorem gaussianFactor_prod_of_invariant {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ₀ : Measure F)
    [μ₀.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) {u : F} (hu : ‖u‖ = 1) {Φ : F → ℝ≥0∞}
    (hΦm : Measurable Φ) (hΦ : ∀ (x : F) (t : ℝ), Φ (x + t • u) = Φ x)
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
  have h := normalized_gaussianWeight_prod hρ hu hΦm hΦ hZv0 hZvtop
  have hG₁ := (gaussian_smul_decomposition hρ hu).2.1
  dsimp only at h ⊢
  rw [hG₁] at h
  rw [hμ, Measure.normalized_withDensity_smul_measure (volume : Measure F) _ hc0 hc]
  exact h

/-- **Gaussian factor of a translation-invariant weight.** If `Φ` is invariant in the unit
direction `u`, its normalized Gaussian weight has law `N(0, ρ⁻¹)` in that direction,
independently of the orthogonal residual. -/
theorem gaussianFactor_of_invariant {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ₀ : Measure F)
    [μ₀.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) {u : F} (hu : ‖u‖ = 1) {Φ : F → ℝ≥0∞}
    (hΦm : Measurable Φ) (hΦ : ∀ (x : F) (t : ℝ), Φ (x + t • u) = Φ x)
    (hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ 0)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ ∞) :
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀)⁻¹ •
      μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)
    P.map (fun x ↦ inner ℝ x u) = gaussianReal 0 (Real.toNNReal ρ⁻¹) ∧
      IndepFun (fun x ↦ inner ℝ x u) (fun x ↦ x - inner ℝ x u • u) P := by
  obtain ⟨hQ, hPmap⟩ := μ₀.gaussianFactor_prod_of_invariant hρ hu hΦm hΦ hZ0 hZ
  let _ := hQ
  have hcoord := (coordinates_gaussian_smul hu).1
  have hres := (coordinates_gaussian_smul hu).2
  dsimp only
  constructor
  · rw [hPmap, Measure.map_map (by fun_prop) (by fun_prop),
      hcoord, Measure.map_fst_prod, measure_univ, one_smul]
  · rw [hPmap, indepFun_map_iff_comp (by fun_prop) (by fun_prop) (by fun_prop), hcoord, hres]
    exact indepFun_prod measurable_id measurable_subtypeVal

end MeasureTheory.Measure
