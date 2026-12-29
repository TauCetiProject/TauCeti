/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Gaussian factors of translation-invariant weights

A probability density obtained by multiplying a centred isotropic Gaussian density by a weight
invariant in a direction splits into a Gaussian factor in that direction and an independent factor
in its orthogonal complement. This is the measure-theoretic form of completing the square in the
orthogonal decomposition.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, Section 2.3.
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
    let e₁ : ℝ ≃ₗ[ℝ] (ℝ ∙ u) := (LinearIsometryEquiv.toSpanUnitSingleton u hu).toLinearEquiv
    let e₂ : ((ℝ ∙ u) × K) ≃ₗ[ℝ] F :=
      (ℝ ∙ u).prodEquivOfIsCompl K (ℝ ∙ u).isCompl_orthogonal
    let e : (ℝ × K) ≃ₗ[ℝ] F :=
      (LinearEquiv.prodCongr e₁ (LinearEquiv.refl ℝ K)).trans e₂
    let T : (ℝ × K) ≃L[ℝ] F := e.toContinuousLinearEquiv
    let G : Measure F := (stdGaussian F).map (σ • ·)
    let G₁ : Measure ℝ := (gaussianReal 0 1).map (σ * ·)
    let G₂ : Measure K := (stdGaussian K).map (σ • ·)
    G = (G₁.prod G₂).map T ∧ G₁ = gaussianReal 0 (Real.toNNReal ρ⁻¹) ∧
      ∀ p, T p = p.1 • u + (p.2 : F) := by
  let K : Submodule ℝ F := (ℝ ∙ u)ᗮ
  let σ : ℝ := Real.sqrt ρ⁻¹
  have hσsq : σ ^ 2 = ρ⁻¹ := Real.sq_sqrt (inv_nonneg.2 hρ.le)
  let e₁ : ℝ ≃ₗ[ℝ] (ℝ ∙ u) :=
    (LinearIsometryEquiv.toSpanUnitSingleton u hu).toLinearEquiv
  let e₂ : ((ℝ ∙ u) × K) ≃ₗ[ℝ] F :=
    (ℝ ∙ u).prodEquivOfIsCompl K (ℝ ∙ u).isCompl_orthogonal
  let e : (ℝ × K) ≃ₗ[ℝ] F :=
    (LinearEquiv.prodCongr e₁ (LinearEquiv.refl ℝ K)).trans e₂
  let T : (ℝ × K) ≃L[ℝ] F := e.toContinuousLinearEquiv
  have hT (p : ℝ × K) : T p = p.1 • u + (p.2 : F) := by
    simp [T, e, e₁, e₂, LinearIsometryEquiv.toSpanUnitSingleton]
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
    exact (normalized_withDensity_smul_measure volume _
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
    let e₁ : ℝ ≃ₗ[ℝ] (ℝ ∙ u) := (LinearIsometryEquiv.toSpanUnitSingleton u hu).toLinearEquiv
    let e₂ : ((ℝ ∙ u) × K) ≃ₗ[ℝ] F :=
      (ℝ ∙ u).prodEquivOfIsCompl K (ℝ ∙ u).isCompl_orthogonal
    let e : (ℝ × K) ≃ₗ[ℝ] F :=
      (LinearEquiv.prodCongr e₁ (LinearEquiv.refl ℝ K)).trans e₂
    let T : (ℝ × K) ≃L[ℝ] F := e.toContinuousLinearEquiv
    let G₁ : Measure ℝ := (gaussianReal 0 1).map (σ * ·)
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x
      ∂volume)⁻¹ • volume.withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)
    ∃ Q : Measure K, IsProbabilityMeasure Q ∧ P = (G₁.prod Q).map T := by
  intro K σ e₁ e₂ e T G₁ P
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
  let Q : Measure K := (∫⁻ y, Φ (y : F) ∂G₂)⁻¹ •
    G₂.withDensity (fun y ↦ Φ (y : F))
  let _ : IsProbabilityMeasure Q := ⟨by
    simpa only [Q, smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul] using
      ENNReal.inv_mul_cancel (hZG ▸ hZG0) (hZG ▸ hZGtop)⟩
  have hmapdensity : ((G₁.prod G₂).withDensity (fun p ↦ Φ (T p))).map T =
      G.withDensity Φ := by
    have hG' : G = (G₁.prod G₂).map T.toHomeomorph.toMeasurableEquiv := hG
    have h := T.toHomeomorph.toMeasurableEquiv.map_withDensity (G₁.prod G₂)
      (fun p ↦ Φ (T p))
    rw [← hG'] at h
    simpa using h
  have hPmap : P = (G₁.prod Q).map T := by
    rw [hP]; simp only [Q]
    rw [← normalized_withDensity_prod_right G₁ G₂ (by fun_prop),
      Measure.map_smul _ T.continuous.aemeasurable]
    simp_rw [← hweight]
    rw [hmapdensity, hZG']
  exact ⟨Q, inferInstance, hPmap⟩

private lemma coordinates_gaussian_smul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ρ : ℝ} (hρ : 0 < ρ) {u : F} (hu : ‖u‖ = 1) :
    let K : Submodule ℝ F := (ℝ ∙ u)ᗮ
    let e₁ : ℝ ≃ₗ[ℝ] (ℝ ∙ u) := (LinearIsometryEquiv.toSpanUnitSingleton u hu).toLinearEquiv
    let e₂ : ((ℝ ∙ u) × K) ≃ₗ[ℝ] F :=
      (ℝ ∙ u).prodEquivOfIsCompl K (ℝ ∙ u).isCompl_orthogonal
    let e : (ℝ × K) ≃ₗ[ℝ] F :=
      (LinearEquiv.prodCongr e₁ (LinearEquiv.refl ℝ K)).trans e₂
    let T : (ℝ × K) ≃L[ℝ] F := e.toContinuousLinearEquiv
    ((fun x ↦ inner ℝ x u) ∘ T = Prod.fst) ∧
      ((fun x ↦ x - inner ℝ x u • u) ∘ T = fun p : ℝ × K ↦ (p.2 : F)) := by
  intro K e₁ e₂ e T
  obtain ⟨-, -, hT⟩ := gaussian_smul_decomposition hρ hu
  -- The helper and the local continuous equivalence are definitionally equal.
  change ∀ p, T p = p.1 • u + (p.2 : F) at hT
  have hcoord : (fun x ↦ inner ℝ x u) ∘ T = Prod.fst := by
    funext p
    have hy : inner ℝ (p.2 : F) u = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.2.property
    simp [hT, inner_add_left, real_inner_smul_left, hy, hu]
  have hres : (fun x ↦ x - inner ℝ x u • u) ∘ T =
      fun p : ℝ × K ↦ (p.2 : F) := by
    funext p
    have hy : inner ℝ (p.2 : F) u = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.2.property
    simp [hT, inner_add_left, real_inner_smul_left, hy, hu]
  exact ⟨hcoord, hres⟩

private theorem gaussianFactor_of_invariant_volume {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ρ : ℝ} (hρ : 0 < ρ) {u : F} (hu : ‖u‖ = 1) {Φ : F → ℝ≥0∞}
    (hΦm : Measurable Φ) (hΦ : ∀ (x : F) (t : ℝ), Φ (x + t • u) = Φ x)
    (hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂volume ≠ 0)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂volume ≠ ∞) :
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x
      ∂volume)⁻¹ • volume.withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)
    P.map (fun x ↦ inner ℝ x u) = gaussianReal 0 (Real.toNNReal ρ⁻¹) ∧
      IndepFun (fun x ↦ inner ℝ x u) (fun x ↦ x - inner ℝ x u • u) P := by
  obtain ⟨Q, hQ, hPmap⟩ := normalized_gaussianWeight_prod hρ hu hΦm hΦ hZ0 hZ
  let _ : IsProbabilityMeasure Q := hQ
  have hG₁ := (gaussian_smul_decomposition hρ hu).2.1
  have hcoord := (coordinates_gaussian_smul hρ hu).1
  have hres := (coordinates_gaussian_smul hρ hu).2
  let _ : IsProbabilityMeasure
      ((∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂volume)⁻¹ •
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)) := ⟨by
    simp only [smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hZ0 hZ⟩
  dsimp only
  constructor
  · rw [hPmap, Measure.map_map (by fun_prop) (by fun_prop),
      hcoord, Measure.map_fst_prod, measure_univ, one_smul, hG₁]
  · apply indepFun_of_identDistrib_pair
      (X := fun p : ℝ × (ℝ ∙ u)ᗮ ↦ p.1) (Y := fun p : ℝ × (ℝ ∙ u)ᗮ ↦ (p.2 : F))
      (indepFun_prod (μ := (gaussianReal 0 1).map (Real.sqrt ρ⁻¹ * ·)) (ν := Q)
        (X := id) (Y := fun y : (ℝ ∙ u)ᗮ ↦ (y : F)) measurable_id measurable_subtypeVal)
    refine ⟨(measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd)).aemeasurable,
      (by fun_prop), ?_⟩
    rw [hPmap, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    exact Prod.ext (congrFun hcoord p).symm (congrFun hres p).symm

/-- **Gaussian factor of a translation-invariant weight.** If `Φ` is invariant in the
unit direction `u`, the normalized density proportional to `exp (-ρ ‖x‖² / 2) Φ(x)` has
Gaussian law `N(0, ρ⁻¹)` in that direction, independently of the orthogonal residual. -/
theorem gaussianFactor_of_invariant {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ₀ : Measure F)
    [μ₀.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) {u : F} (hu : ‖u‖ = 1) {Φ : F → ℝ≥0∞}
    (hΦm : Measurable Φ) (hΦ : ∀ (x : F) (t : ℝ), Φ (x + t • u) = Φ x)
    (hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ 0)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ ∞) :
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀)⁻¹ •
      μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)
    P.map (fun x ↦ inner ℝ x u) = gaussianReal 0 (Real.toNNReal ρ⁻¹) ∧
      IndepFun (fun x ↦ inner ℝ x u) (fun x ↦ x - inner ℝ x u • u) P := by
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
  have h := gaussianFactor_of_invariant_volume hρ hu hΦm hΦ hZv0 hZvtop
  dsimp only at h ⊢
  rw [hμ, normalized_withDensity_smul_measure (volume : Measure F) _ hc0 hc]
  exact h

end TauCeti
