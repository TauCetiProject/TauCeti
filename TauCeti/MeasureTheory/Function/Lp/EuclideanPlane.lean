/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Curry
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Polar coordinates for Lᵖ on the Euclidean plane

The angular variable carries Haar probability measure, so the radial measure is
`2π r dr`. In this normalization `MeasureTheory.Lp.planePolarEquiv` identifies planar
`Lᵖ` with the space of `Lᵖ` families of circle functions, for finite `p`. For `p = 2`
this allows the Fourier transform to be decomposed along circles of constant frequency.

We use Mathlib's `Measure.measurePreserving_homeomorphUnitSphereProd`, the uniform angle
law `TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle` and `Lp.curryEquiv`.
The normalization follows the surface measure calculation in
`TauCeti.MeasureTheory.Integral.HaarToSphere.Complex`.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal Real

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "𝕋" => AddCircle (2 * π)
local notation "R" => Ioi (0 : ℝ)
attribute [local instance] TauCeti.Probability.factTwoPiPosUniformCircle
local notation "σ" => AddCircle.haarAddCircle (T := 2 * π)
local notation "ν" => (ENNReal.ofReal (2 * π) • Measure.volumeIoiPow 1)

namespace TauCeti

/-- Polar coordinates with a positive radius and a circle-valued angle form a measurable
embedding into the plane. -/
theorem measurableEmbedding_smul_circleSphereHomeomorph :
    MeasurableEmbedding (fun p : R × 𝕋 ↦ (p.1 : ℝ) • (circleSphereHomeomorph p.2 : E)) := by
  let e := circleSphereHomeomorph.prodCongr (Homeomorph.refl R)
  have h := (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E)).compl).comp
    ((homeomorphUnitSphereProd E).symm.measurableEmbedding.comp
      (e.measurableEmbedding.comp (Homeomorph.prodComm R 𝕋).measurableEmbedding))
  simpa only [Function.comp_def, homeomorphUnitSphereProd_symm_apply_coe,
    e, Homeomorph.coe_prodComm, Homeomorph.coe_prodCongr, Homeomorph.refl_apply,
    Prod.map_fst, Prod.map_snd, Prod.fst_swap, Prod.snd_swap, id_eq] using h

/-- Polar coordinates carry `2π r dr` times Haar probability to planar Lebesgue measure. -/
theorem measurePreserving_smul_circleSphereHomeomorph :
    MeasurePreserving (fun p : R × 𝕋 ↦ (p.1 : ℝ) • (circleSphereHomeomorph p.2 : E))
      ((ν).prod σ) volume := by
  have hmass : (volume : Measure E).toSphere univ = ENNReal.ofReal (2 * π) := by
    rw [toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    norm_num
  have hangle : MeasurePreserving circleSphereHomeomorph (ENNReal.ofReal (2 * π) • σ)
      (volume : Measure E).toSphere := by
    refine ⟨circleSphereHomeomorph.measurable, ?_⟩
    rw [Measure.map_smul _ circleSphereHomeomorph.measurable.aemeasurable,
      Probability.map_circleSphereHomeomorph_haarAddCircle, Probability.uniformSphereMeasure_def,
      smul_smul, hmass, ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, one_smul]
  have hprod := hangle.prod (MeasurePreserving.id (Measure.volumeIoiPow 1))
  have hswap : MeasurePreserving Prod.swap ((ν).prod σ)
      ((ENNReal.ofReal (2 * π) • σ).prod (Measure.volumeIoiPow 1)) := by
    rw [Measure.prod_smul_left, ← Measure.prod_smul_right]
    exact Measure.measurePreserving_swap
  have hpolar := MeasurePreserving.symm (homeomorphUnitSphereProd E).toMeasurableEquiv
    (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hpolar
  have hcoe := measurePreserving_subtypeVal (μa := volume) (measurableSet_singleton (0 : E)).compl
  rw [restrict_compl_singleton] at hcoe
  simpa only [Function.comp_def, Homeomorph.toMeasurableEquiv_symm_coe,
    homeomorphUnitSphereProd_symm_apply_coe,
    Prod.map_fst, Prod.map_snd, Prod.fst_swap, Prod.snd_swap, id_eq] using
    hcoe.comp (hpolar.comp (hprod.comp hswap))

end TauCeti

namespace MeasureTheory.Lp

variable (𝕜 F : Type*) [NormedRing 𝕜] [NormedAddCommGroup F] [Module 𝕜 F]
  [IsBoundedSMul 𝕜 F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem surjective_compMeasurePreserving_planePolar :
    Function.Surjective (compMeasurePreservingₗᵢ 𝕜 _
      measurePreserving_smul_circleSphereHomeomorph :
        Lp F p (volume : Measure E) →ₗᵢ[𝕜] Lp F p ((ν).prod σ)) := by
  intro f
  apply (mem_range_compMeasurePreservingₗᵢ_iff 𝕜
    measurePreserving_smul_circleSphereHomeomorph f).2
  exact (Lp.aestronglyMeasurable f).mono measurableEmbedding_smul_circleSphereHomeomorph.comap_eq.ge

/-- Polar decomposition of planar `Lᵖ` into angular sections with radial measure `2π r dr`. -/
def planePolarEquiv (hp : p ≠ ∞) :
    Lp F p (volume : Measure E) ≃ₗᵢ[𝕜] Lp (Lp F p σ) p ν :=
  (LinearIsometryEquiv.ofSurjective _ (surjective_compMeasurePreserving_planePolar 𝕜 F)).trans
    (curryEquiv 𝕜 F ν σ hp)

variable {F}

/-- Almost every angular section is represented by the polar pullback of the function. -/
theorem ae_ae_planePolarEquiv_apply (hp : p ≠ ∞) (f : Lp F p (volume : Measure E)) :
    ∀ᵐ r ∂ν, ∀ᵐ θ ∂σ, planePolarEquiv 𝕜 F hp f r θ =
      f ((r : ℝ) • (circleSphereHomeomorph θ : E)) := by
  rw [planePolarEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_ofSurjective,
    compMeasurePreservingₗᵢ_apply, curryEquiv_apply]
  filter_upwards [ae_ae_curryₗᵢ_apply 𝕜 hp
    (compMeasurePreserving _ measurePreserving_smul_circleSphereHomeomorph f),
    Measure.ae_ae_of_ae_prod (coeFn_compMeasurePreserving f
      measurePreserving_smul_circleSphereHomeomorph)] with r hr hr'
  filter_upwards [hr, hr'] with θ h h' using h.trans h'

end MeasureTheory.Lp
