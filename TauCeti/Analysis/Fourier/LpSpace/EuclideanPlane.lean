/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.EuclideanPlane
public import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# The planar Fourier transform in polar coordinates

`MeasureTheory.Lp.fourierCircleEquiv` and `MeasureTheory.Lp.fourierInvCircleEquiv` identify
planar `L²` with square-integrable families of angular sections over the radial measure
`2πρ dρ`. On `L¹ ∩ L²` the sections agree almost everywhere with the corresponding Fourier
integrals. Changing the sign of the kernel translates each section by half a turn for
almost every radius.
-/

public noncomputable section

open TauCeti
open scoped Real FourierTransform ENNReal

namespace MeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "𝕋" => AddCircle (2 * π)
attribute [local instance] TauCeti.Probability.factTwoPiPosUniformCircle
local notation "σ" => AddCircle.haarAddCircle (T := 2 * π)
local notation "ν" => (ENNReal.ofReal (2 * π) • Measure.volumeIoiPow 1)
local notation "H" => Lp ℂ 2 σ
local notation "V" => Lp ℂ 2 (volume : Measure E)

namespace Lp

/-- The unitary Fourier transform in polar coordinates, with angular Haar probability
and radial measure `2πρ dρ`. -/
def fourierCircleEquiv : V ≃ₗᵢ[ℂ] Lp H 2 ν :=
  (Lp.fourierTransformₗᵢ E ℂ).trans (Lp.planePolarEquiv ℂ ℂ (by simp))

/-- The Fourier transform followed by passage to angular sections. -/
theorem fourierCircleEquiv_apply (f : V) :
    fourierCircleEquiv f = Lp.planePolarEquiv ℂ ℂ (by simp) (𝓕 f) := by
  rw [fourierCircleEquiv, LinearIsometryEquiv.trans_apply, Lp.fourierTransformₗᵢ_apply]

/-- The angular sections are represented by the `L²` Fourier transform in polar coordinates. -/
theorem ae_ae_fourierCircleEquiv_apply (f : V) :
    ∀ᵐ ρ ∂ν, ∀ᵐ ψ ∂σ, fourierCircleEquiv f ρ ψ =
      (𝓕 f : V) ((ρ : ℝ) • (circleSphereHomeomorph ψ : E)) := by
  rw [fourierCircleEquiv_apply]
  exact Lp.ae_ae_planePolarEquiv_apply ℂ _ _

/-- The positive-frequency convention uses the inverse Fourier transform in polar coordinates. -/
def fourierInvCircleEquiv : V ≃ₗᵢ[ℂ] Lp H 2 ν :=
  (Lp.fourierTransformₗᵢ E ℂ).symm.trans (Lp.planePolarEquiv ℂ ℂ (by simp))

/-- The inverse Fourier transform followed by passage to angular sections. -/
theorem fourierInvCircleEquiv_apply (f : V) :
    fourierInvCircleEquiv f = Lp.planePolarEquiv ℂ ℂ (by simp) (𝓕⁻ f) := by
  rw [fourierInvCircleEquiv, LinearIsometryEquiv.trans_apply, Lp.fourierTransformₗᵢ_symm_apply]

/-- The angular sections are represented by the inverse `L²` Fourier transform in polar
coordinates. -/
theorem ae_ae_fourierInvCircleEquiv_apply (f : V) :
    ∀ᵐ ρ ∂ν, ∀ᵐ ψ ∂σ, fourierInvCircleEquiv f ρ ψ =
      (𝓕⁻ f : V) ((ρ : ℝ) • (circleSphereHomeomorph ψ : E)) := by
  rw [fourierInvCircleEquiv_apply]
  exact Lp.ae_ae_planePolarEquiv_apply ℂ _ _

/-- Inverting the sign of the Fourier kernel shifts the angular sections by half a turn. -/
theorem fourierInvCircleEquiv_ae_eq_translateLp (f : V) :
    fourierInvCircleEquiv f =ᵐ[ν] fun ρ ↦
      Measure.translateLp σ 2 (π : 𝕋) (fourierCircleEquiv f ρ) := by
  have h := measurePreserving_smul_circleSphereHomeomorph.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_fourierInv f)
  filter_upwards [ae_ae_fourierInvCircleEquiv_apply f, Measure.ae_ae_of_ae_prod h,
    ae_ae_fourierCircleEquiv_apply f] with ρ h₁ h₂ h₃
  apply Lp.ext
  have hs := (measurePreserving_add_right σ (π : 𝕋)).quasiMeasurePreserving
  filter_upwards [h₁, h₂, hs.ae h₃, Measure.coeFn_translateLp (π : 𝕋) (fourierCircleEquiv f ρ)]
    with ψ hψ hψ' hsψ ht
  simp only [Function.comp_apply] at hψ' ht
  rw [hψ, hψ', ht, hsψ, circleSphereHomeomorph_add_pi, smul_neg]

end Lp

/-- For an integrable, square-integrable function, almost every angular section is
represented by its Fourier integral restricted to the circle. -/
theorem Integrable.ae_ae_fourierCircleEquiv_toLp {f : E → ℂ} (hf : Integrable f)
    (h₂ : MemLp f 2) :
    ∀ᵐ ρ ∂ν, ∀ᵐ ψ ∂σ, Lp.fourierCircleEquiv (h₂.toLp f) ρ ψ =
      𝓕 f ((ρ : ℝ) • (circleSphereHomeomorph ψ : E)) := by
  rw [Lp.fourierCircleEquiv_apply]
  exact Lp.ae_ae_planePolarEquiv_apply_of_ae_eq ℂ _ (hf.coeFn_fourier_toLp h₂)

/-- For an integrable, square-integrable function, almost every angular section is
represented by its inverse Fourier integral restricted to the circle. -/
theorem Integrable.ae_ae_fourierInvCircleEquiv_toLp {f : E → ℂ} (hf : Integrable f)
    (h₂ : MemLp f 2) :
    ∀ᵐ ρ ∂ν, ∀ᵐ ψ ∂σ, Lp.fourierInvCircleEquiv (h₂.toLp f) ρ ψ =
      𝓕⁻ f ((ρ : ℝ) • (circleSphereHomeomorph ψ : E)) := by
  rw [Lp.fourierInvCircleEquiv_apply]
  exact Lp.ae_ae_planePolarEquiv_apply_of_ae_eq ℂ _ (hf.coeFn_fourierInv_toLp h₂)

end MeasureTheory
