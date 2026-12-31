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
invariant under translations in a subspace splits into a Gaussian factor on that subspace and
an independent factor on its orthogonal complement. The unit-vector laws express the same
decomposition in the scalar coordinate along a line.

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
    {σ : ℝ} (hσ : σ ≠ 0) (L : Submodule ℝ F) {Φ : F → ℝ≥0∞}
    (hΦm : AEMeasurable Φ volume) (hΦ : ∀ x v, v ∈ L → Φ (x + v) = Φ x) :
    let G₁ : Measure L := (stdGaussian L).map (σ • ·)
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))) * Φ x
      ∂volume)⁻¹ • volume.withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))) * Φ x)
    let Q : Measure Lᗮ := (∫⁻ y : Lᗮ, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2))) *
      Φ (y : F) ∂volume)⁻¹ • volume.withDensity
        (fun y : Lᗮ ↦ ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2))) * Φ (y : F))
    P = (G₁.prod Q).map (fun p ↦ (p.1 : F) + p.2) := by
  intro G₁ P Q
  let T := (L.prodEquivOfIsCompl Lᗮ L.isCompl_orthogonal).toContinuousLinearEquiv
  have hT (p : L × Lᗮ) : T p = (p.1 : F) + p.2 :=
    L.coe_prodEquivOfIsCompl' Lᗮ L.isCompl_orthogonal p
  rw [← funext hT]
  let G : Measure F := (stdGaussian F).map (σ • ·)
  let G₂ : Measure Lᗮ := (stdGaussian Lᗮ).map (σ • ·)
  have hG : G = (G₁.prod G₂).map T := by
    simpa only [funext hT] using (L.map_add_prod_map_smul_stdGaussian σ).symm
  have hΦG : AEMeasurable Φ G := hΦm.mono_ac (by
    dsimp only [G]
    rw [TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm F hσ]
    exact withDensity_absolutelyContinuous _ _)
  have hΦT : AEMeasurable (fun p ↦ Φ (T p)) (G₁.prod G₂) :=
    (hG ▸ hΦG).comp_measurable T.continuous.measurable
  have hP : P = (∫⁻ x, Φ x ∂G)⁻¹ • G.withDensity Φ :=
    TauCeti.Probability.normalized_withDensity_map_smul_stdGaussian hσ
  have hweight (p : L × Lᗮ) : Φ (T p) = Φ (p.2 : F) := by
    rw [hT, add_comm, hΦ _ _ p.1.property]
  have hΦ₂ : AEMeasurable (fun y : Lᗮ ↦ Φ (y : F)) G₂ := by
    simpa [hweight, lintegral_const, measure_univ] using hΦT.lintegral_prod_left'
  have hZG' : ∫⁻ x, Φ x ∂G = ∫⁻ p, Φ (T p) ∂(G₁.prod G₂) :=
    hG.symm ▸ lintegral_map' (hG ▸ hΦG) T.continuous.aemeasurable
  let R : Measure Lᗮ := (∫⁻ y, Φ (y : F) ∂G₂)⁻¹ •
    G₂.withDensity (fun y ↦ Φ (y : F))
  have hQ : Q = R :=
    TauCeti.Probability.normalized_withDensity_map_smul_stdGaussian hσ
  rw [hQ]
  simp only [hP, R, ← Measure.normalized_withDensity_prod_right G₁ G₂ hΦ₂,
    Measure.map_smul _ T.continuous.aemeasurable]
  simp_rw [← hweight]
  rw [← hZG', hG]
  congr 1
  exact (T.toHomeomorph.measurableEmbedding.map_withDensity_comp Φ (μ := G₁.prod G₂)).symm

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- A normalized Gaussian weighted by an almost-everywhere measurable function invariant under
translations in `L` splits under orthogonal addition into the Gaussian of covariance `ρ⁻¹ I` on
`L` and the normalized measure with density proportional to `exp (-ρ ‖y‖² / 2) Φ(y)` on `Lᗮ`.
If the normalizer is zero or infinite, both sides are the zero measure. -/
theorem gaussianFactor_prod_of_submodule_invariant {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ₀ : Measure F) [μ₀.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) (L : Submodule ℝ F)
    {Φ : F → ℝ≥0∞} (hΦm : AEMeasurable Φ μ₀) (hΦ : ∀ x v, v ∈ L → Φ (x + v) = Φ x) :
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀)⁻¹ •
      μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)
    let Q : Measure Lᗮ := (∫⁻ y : Lᗮ, ENNReal.ofReal (Real.exp (-(ρ * ‖y‖ ^ 2 / 2))) *
      Φ (y : F) ∂volume)⁻¹ • volume.withDensity
        (fun y : Lᗮ ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖y‖ ^ 2 / 2))) * Φ (y : F))
    P = (((stdGaussian L).map (Real.sqrt ρ⁻¹ • ·)).prod Q).map (fun p ↦ (p.1 : F) + p.2) := by
  let c : ℝ≥0∞ := μ₀.addHaarScalarFactor (volume : Measure F)
  have hc0 : c ≠ 0 := by
    simpa [c] using
      (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ₀ (volume : Measure F)).ne'
  have hc : c ≠ ∞ := ENNReal.coe_ne_top
  have hμ : μ₀ = c • (volume : Measure F) :=
    Measure.isAddLeftInvariant_eq_smul μ₀ (volume : Measure F)
  have hΦv : AEMeasurable Φ volume :=
    (aemeasurable_smul_measure_iff hc0).1 (hμ ▸ hΦm)
  have hexp (r : ℝ) : -r ^ 2 / (2 * (Real.sqrt ρ⁻¹) ^ 2) = -(ρ * r ^ 2 / 2) := by
    rw [Real.sq_sqrt (inv_nonneg.2 hρ.le)]
    field_simp
  have h := normalized_gaussianWeight_prod (Real.sqrt_ne_zero'.2 (inv_pos.2 hρ)) L hΦv hΦ
  dsimp only at h ⊢
  rw [hμ, Measure.normalized_withDensity_smul_measure (volume : Measure F) _ hc0 hc]
  simpa only [hexp] using h

/-- The transverse factor of a normalized Gaussian weight invariant under translations in `L` is a
probability measure when the normalizer of the original weight is nonzero and finite. -/
theorem isProbabilityMeasure_gaussianFactor_of_submodule_invariant {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (μ₀ : Measure F) [μ₀.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ)
    (L : Submodule ℝ F) {Φ : F → ℝ≥0∞} (hΦm : AEMeasurable Φ μ₀)
    (hΦ : ∀ x v, v ∈ L → Φ (x + v) = Φ x)
    (hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ 0)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ ∞) :
    IsProbabilityMeasure ((∫⁻ y : Lᗮ, ENNReal.ofReal (Real.exp (-(ρ * ‖y‖ ^ 2 / 2))) *
      Φ (y : F) ∂volume)⁻¹ • volume.withDensity
        (fun y : Lᗮ ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖y‖ ^ 2 / 2))) * Φ (y : F))) := by
  have h := congrArg (fun μ : Measure F ↦ μ univ)
    (μ₀.gaussianFactor_prod_of_submodule_invariant hρ L hΦm hΦ)
  let _ : IsProbabilityMeasure ((stdGaussian L).map (Real.sqrt ρ⁻¹ • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hZ0 hZ, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at h
  exact ⟨h.symm⟩

/-- Under a normalized Gaussian weight invariant under translations in `L`, the projections
onto `L` and `Lᗮ` are independent. This includes zero and infinite normalizers, for which the
normalized measure is zero. -/
theorem indepFun_orthogonalProjectionOnto_of_submodule_invariant
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ₀ : Measure F) [μ₀.IsAddHaarMeasure]
    {ρ : ℝ} (hρ : 0 < ρ) (L : Submodule ℝ F) {Φ : F → ℝ≥0∞}
    (hΦm : AEMeasurable Φ μ₀) (hΦ : ∀ x v, v ∈ L → Φ (x + v) = Φ x) :
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀)⁻¹ •
      μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)
    IndepFun L.orthogonalProjectionOnto Lᗮ.orthogonalProjectionOnto P := by
  intro P
  by_cases hP : P = 0
  · rw [hP]
    simp [indepFun_iff_measure_inter_preimage_eq_mul]
  have hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ 0 :=
    fun h ↦ hP (Measure.measure_univ_eq_zero.1 (by simp [P, h]))
  have hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀ ≠ ∞ :=
    fun h ↦ hP (by simp [P, h])
  let _ := μ₀.isProbabilityMeasure_gaussianFactor_of_submodule_invariant hρ L hΦm hΦ hZ0 hZ
  have h₁ : (L.orthogonalProjectionOnto : F → L) ∘
      (fun p : L × Lᗮ ↦ (p.1 : F) + p.2) = Prod.fst := by
    funext p
    simp [L.orthogonalProjectionOnto_apply_of_mem_orthogonal p.2.property]
  have h₂ : (Lᗮ.orthogonalProjectionOnto : F → Lᗮ) ∘
      (fun p : L × Lᗮ ↦ (p.1 : F) + p.2) = Prod.snd := by
    funext p
    simp [L.orthogonalProjectionOnto_orthogonal_apply_eq_zero p.1.property]
  dsimp only [P]
  rw [μ₀.gaussianFactor_prod_of_submodule_invariant hρ L hΦm hΦ,
    indepFun_map_iff_comp (by fun_prop) (by fun_prop) (by fun_prop), h₁, h₂]
  exact indepFun_prod measurable_id measurable_id

/-- **Product law of an almost-everywhere measurable, translation-invariant Gaussian weight.**
The transverse factor has density proportional to `exp (-ρ ‖y‖² / 2) Φ(y)` on the orthogonal
complement of `u`.
The original law is the image of its product with `N(0, ρ⁻¹)` under orthogonal addition.
The identity includes zero and infinite normalizers, for which both sides vanish. -/
theorem gaussianFactor_prod_of_invariant {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ₀ : Measure F)
    [μ₀.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) {u : F} (hu : ‖u‖ = 1) {Φ : F → ℝ≥0∞}
    (hΦm : AEMeasurable Φ μ₀) (hΦ : ∀ (x : F) (t : ℝ), Φ (x + t • u) = Φ x) :
    let P : Measure F := (∫⁻ x, ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x ∂μ₀)⁻¹ •
      μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖x‖ ^ 2 / 2))) * Φ x)
    let K : Submodule ℝ F := (ℝ ∙ u)ᗮ
    let Q : Measure K := (∫⁻ y : K, ENNReal.ofReal (Real.exp (-(ρ * ‖y‖ ^ 2 / 2))) *
      Φ (y : F) ∂volume)⁻¹ • volume.withDensity
        (fun y : K ↦ ENNReal.ofReal (Real.exp (-(ρ * ‖y‖ ^ 2 / 2))) * Φ (y : F))
    P = ((gaussianReal 0 (Real.toNNReal ρ⁻¹)).prod Q).map
      ((ContinuousLinearEquiv.prodComm ℝ ℝ K).trans (orthogonalLineEquiv u hu)) := by
  intro P K Q
  have hΦL (x v : F) (hv : v ∈ ℝ ∙ u) : Φ (x + v) = Φ x := by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact hΦ x t
  let σ := Real.sqrt ρ⁻¹
  let e := LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) u hu
  have he : ((stdGaussian ℝ).map (σ * ·)).map e = (stdGaussian (ℝ ∙ u)).map (σ • ·) := by
    rw [Measure.map_map e.continuous.measurable (by fun_prop), ← stdGaussian_map e,
      Measure.map_map (by fun_prop) e.continuous.measurable]
    congr 1
    funext t
    exact e.map_smul σ t
  have hG₁ : (stdGaussian ℝ).map (σ * ·) = gaussianReal 0 (Real.toNNReal ρ⁻¹) := by
    rw [TauCeti.Probability.map_const_mul_stdGaussian_real]
    congr 1
    ext
    exact (Real.sq_sqrt (inv_nonneg.2 hρ.le)).trans
      (Real.coe_toNNReal _ (inv_nonneg.2 hρ.le)).symm
  have hprod := Measure.map_prod_map ((stdGaussian ℝ).map (σ * ·)) Q
    e.continuous.measurable measurable_id
  rw [he, hG₁, Measure.map_id] at hprod
  dsimp only [P]
  rw [μ₀.gaussianFactor_prod_of_submodule_invariant hρ (ℝ ∙ u) hΦm hΦL, hprod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext ⟨t, y⟩
  -- Expose the composed maps before rewriting with the line isometry and line coordinates.
  change (e t : F) + (y : F) = orthogonalLineEquiv u hu (y, t)
  simp [e, orthogonalLineEquiv_apply, add_comm]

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
  have hΦL (x v : F) (hv : v ∈ ℝ ∙ u) : Φ (x + v) = Φ x := by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact hΦ x t
  have hPmap := μ₀.gaussianFactor_prod_of_invariant hρ hu hΦm hΦ
  let _ := μ₀.isProbabilityMeasure_gaussianFactor_of_submodule_invariant hρ (ℝ ∙ u) hΦm hΦL hZ0 hZ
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
