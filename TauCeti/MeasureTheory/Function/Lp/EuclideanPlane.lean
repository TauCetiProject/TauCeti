/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Curry
public import TauCeti.MeasureTheory.Integral.HaarToSphere.EuclideanPlane
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Polar coordinates for Lᵖ on the Euclidean plane

The angular variable carries Haar probability measure, so the radial measure is
`2π r dr`. In this normalization `MeasureTheory.Lp.planePolarEquiv` identifies planar
`Lᵖ` with the space of `Lᵖ` families of circle functions, for `1 ≤ p < ∞`. For `p = 2`
this allows the Fourier transform to be decomposed along circles of constant frequency.

The equivalence combines `TauCeti.measurePreserving_smul_circleSphereHomeomorph` with
`MeasureTheory.Lp.curryEquiv`.
-/

public noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal Real

local notation "E" => EuclideanSpace ℝ (Fin 2)
attribute [local instance] TauCeti.Probability.factTwoPiPosUniformCircle
local notation "σ" => AddCircle.haarAddCircle (T := 2 * π)
local notation "ν" => (ENNReal.ofReal (2 * π) • Measure.volumeIoiPow 1)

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

/-- The polar equivalence curries the measure-preserving pullback to radius and angle. -/
@[simp]
theorem planePolarEquiv_apply (hp : p ≠ ∞) (f : Lp F p (volume : Measure E)) :
    planePolarEquiv 𝕜 F hp f = curryₗᵢ 𝕜 F ν σ hp
      (compMeasurePreserving _ measurePreserving_smul_circleSphereHomeomorph f) := by
  rw [planePolarEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_ofSurjective,
    compMeasurePreservingₗᵢ_apply, curryEquiv_apply]

/-- Almost every angular section is represented by the polar pullback of the function. -/
theorem ae_ae_planePolarEquiv_apply (hp : p ≠ ∞) (f : Lp F p (volume : Measure E)) :
    ∀ᵐ r ∂ν, ∀ᵐ θ ∂σ, planePolarEquiv 𝕜 F hp f r θ =
      f ((r : ℝ) • (circleSphereHomeomorph θ : E)) := by
  rw [planePolarEquiv_apply]
  filter_upwards [ae_ae_curryₗᵢ_apply 𝕜 hp
    (compMeasurePreserving _ measurePreserving_smul_circleSphereHomeomorph f),
    Measure.ae_ae_of_ae_prod (coeFn_compMeasurePreserving f
      measurePreserving_smul_circleSphereHomeomorph)] with r hr hr'
  filter_upwards [hr, hr'] with θ h h' using h.trans h'

/-- The angular sections can be computed using any almost-everywhere representative of `f`. -/
theorem ae_ae_planePolarEquiv_apply_of_ae_eq (hp : p ≠ ∞) {f : Lp F p (volume : Measure E)}
    {g : E → F} (hfg : ⇑f =ᵐ[volume] g) :
    ∀ᵐ r ∂ν, ∀ᵐ θ ∂σ, planePolarEquiv 𝕜 F hp f r θ =
      g ((r : ℝ) • (circleSphereHomeomorph θ : E)) := by
  have h := measurePreserving_smul_circleSphereHomeomorph.quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [ae_ae_planePolarEquiv_apply 𝕜 hp f, Measure.ae_ae_of_ae_prod h] with r hr hr'
  filter_upwards [hr, hr'] with θ hθ hθ' using hθ.trans hθ'

end MeasureTheory.Lp
