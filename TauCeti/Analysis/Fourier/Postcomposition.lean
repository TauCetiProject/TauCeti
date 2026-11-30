/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
public import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# The Fourier transform on `L²` and maps applied to the values

Let `E` be a finite-dimensional real inner product space and `F`, `G` complex Hilbert spaces. A
continuous complex-linear map `L : F → G` commutes with the Fourier transform on `L²`,
`𝓕 (L ∘ f) = L ∘ 𝓕 f`, and with Fourier multipliers, so the Fourier transform of a vector field
can be computed one component at a time. A conjugate-linear map `L` exchanges the Fourier
transform and its inverse, `𝓕 (L ∘ f) = L ∘ 𝓕⁻ f`. Since `𝓕⁻ f ξ = 𝓕 f (-ξ)`, it conjugates and
reflects the symbol of a Fourier multiplier: `T_m (L ∘ f) = L ∘ T_{m'} f` with
`m'(ξ) = conj (m (-ξ))`.

For `L` the complex conjugation, a multiplier with `m (-ξ) = conj (m ξ)` commutes with
conjugation, so it maps real functions to real functions. This is how operators defined on
complex-valued functions, such as the Riesz transforms, act on real functions and fields. Unlike
the corresponding results for Schwartz functions and tempered distributions, these statements
allow symbols that are not smooth.

## Main declarations

* `MeasureTheory.Lp.fourier_compLp`: `𝓕 (L ∘ f) = L ∘ 𝓕 f` for a linear map `L`, and
  `MeasureTheory.Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp`: the Fourier transform of a
  component `⟪v, u⟫` of a real field `u` is the component along `v` of the Fourier transform of
  the complexification of `u`.
* `MeasureTheory.Lp.fourierMultiplierCLM_compLp`: `T_m (L ∘ f) = L ∘ T_m f` for a linear map `L`.
* `MeasureTheory.Lp.fourier_conj_compLp`: `𝓕 (L ∘ f) = L ∘ 𝓕⁻ f` for a conjugate-linear map `L`.
* `MeasureTheory.Lp.coeFn_fourierInv`: `𝓕⁻ f ξ = 𝓕 f (-ξ)` almost everywhere.
* `MeasureTheory.Lp.fourierMultiplierCLM_conj_compLp`: a conjugate-linear map conjugates and
  reflects the symbol of a multiplier, and `MeasureTheory.Lp.star_fourierMultiplierCLM_apply` is
  the case of complex conjugation.
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

namespace MeasureTheory.Lp

/-- The Fourier transform on `L²` commutes with a continuous linear map applied to the values. -/
@[simp]
theorem fourier_compLp (L : F →L[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (L.compLp f) = L.compLp (𝓕 f) := by
  refine toTemperedDistribution_injective ?_
  simp only [← fourier_toTemperedDistribution_eq]
  ext φ
  rw [TemperedDistribution.fourier_apply, toTemperedDistribution_compLp_apply,
    toTemperedDistribution_compLp_apply, ← fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply]

/-- The inverse Fourier transform on `L²` commutes with a continuous linear map applied to the
values. -/
@[simp]
theorem fourierInv_compLp (L : F →L[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    𝓕⁻ (L.compLp f) = L.compLp (𝓕⁻ f) := by
  have h := fourier_compLp L (𝓕⁻ f)
  rw [fourier_fourierInv_eq] at h
  rw [← h, fourierInv_fourier_eq]

/-- A Fourier multiplier on `L²` commutes with a continuous linear map applied to the values. -/
@[simp]
theorem fourierMultiplierCLM_compLp (m : Lp ℂ ∞ (volume : Measure E)) (L : F →L[ℂ] G)
    (f : Lp F 2 (volume : Measure E)) :
    fourierMultiplierCLM G m (L.compLp f) = L.compLp (fourierMultiplierCLM F m f) := by
  rw [fourierMultiplierCLM_apply, fourierMultiplierCLM_apply, fourier_compLp, ← fourierInv_compLp]
  congr 1
  apply Lp.ext
  filter_upwards [coeFn_lpSMul (r := 2) m (L.compLp (𝓕 f)), L.coeFn_compLp (𝓕 f),
    L.coeFn_compLp (m • 𝓕 f : Lp F 2 (volume : Measure E)), coeFn_lpSMul (r := 2) m (𝓕 f)]
    with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₃, Pi.smul_apply', h₂, h₄, Pi.smul_apply', map_smul]

/-- **Components of the Fourier transform of a real field.** Let `u` be a square integrable field
with values in a real Hilbert space `X`. The Fourier transform of its component `⟪v, u⟫` along
`v : X`, regarded as a complex function, is the component along `v` of the Fourier transform of
`u`, regarded as a field with values in the Hilbert-space complexification of `X`. -/
theorem coeFn_fourier_ofRealCLM_comp_innerSL_compLp {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (v : X) (u : Lp X 2 (volume : Measure E)) :
    (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp u) : Lp ℂ 2 (volume : Measure E))
      =ᵐ[volume] fun ξ ↦ inner ℂ (WithLp.toLp 2 (TauCeti.Complexification.ofReal v))
        (𝓕 ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume u) ξ) := by
  set L := innerSL ℂ (WithLp.toLp 2 (TauCeti.Complexification.ofReal v))
  have h : (Complex.ofRealCLM ∘L innerSL ℝ v).compLp u =
      L.compLp ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume u) := by
    apply Lp.ext
    filter_upwards [(Complex.ofRealCLM ∘L innerSL ℝ v).coeFn_compLp u,
      L.coeFn_compLp ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume u),
      (WithLp.complexificationOfRealₗᵢ X).coeFn_compLpₗᵢ u] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp [L]
  rw [h, fourier_compLp]
  exact L.coeFn_compLp _

/-- A conjugate-linear map applied to the values exchanges the Fourier transform on `L²` and its
inverse: `𝓕 (L ∘ f) = L ∘ 𝓕⁻ f`. -/
@[simp]
theorem fourier_conj_compLp (L : F →L⋆[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (L.compLp f : Lp G 2 (volume : Measure E)) = L.compLp (𝓕⁻ f) := by
  refine toTemperedDistribution_injective ?_
  simp only [← fourier_toTemperedDistribution_eq, ← fourierInv_toTemperedDistribution_eq,
    ← TemperedDistribution.conjPostcompCLM_toTemperedDistribution_eq,
    TemperedDistribution.fourier_conjPostcompCLM]

/-- A conjugate-linear map applied to the values exchanges the inverse Fourier transform on `L²`
and the Fourier transform: `𝓕⁻ (L ∘ f) = L ∘ 𝓕 f`. -/
@[simp]
theorem fourierInv_conj_compLp (L : F →L⋆[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    𝓕⁻ (L.compLp f : Lp G 2 (volume : Measure E)) = L.compLp (𝓕 f) := by
  have h := fourier_conj_compLp L (𝓕 f)
  rw [fourierInv_fourier_eq] at h
  rw [← h, fourierInv_fourier_eq]

/-- The inverse Fourier transform on `L²` is the reflection of the Fourier transform:
`𝓕⁻ f ξ = 𝓕 f (-ξ)` for almost every `ξ`. -/
theorem coeFn_fourierInv (f : Lp F 2 (volume : Measure E)) :
    (𝓕⁻ f : Lp F 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦ 𝓕 f (-ξ) := by
  have hneg := (Lp.memLp (𝓕 f)).comp_measurePreserving (Measure.measurePreserving_neg volume)
  refine ae_eq_of_toTemperedDistribution_apply_eq _ (hneg.locallyIntegrable (by norm_num))
    fun φ ↦ ?_
  -- Reflecting the test function turns its inverse Fourier transform into its Fourier transform.
  set ψ : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv φ
  have hψ : 𝓕 ψ = 𝓕⁻ φ := by
    ext ξ
    simp [ψ, SchwartzMap.fourierInv_apply_eq_fourier_neg]
  calc ((𝓕⁻ f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) φ
      = ((𝓕 f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) ψ := by
        rw [← fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply, ← hψ,
          ← TemperedDistribution.fourier_apply, fourier_toTemperedDistribution_eq]
    _ = ∫ ξ, φ ξ • 𝓕 f (-ξ) := by
        rw [toTemperedDistribution_apply, ← integral_neg_eq_self]
        simp [ψ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

/-- **Conjugation of Fourier multipliers on `L²`.** A conjugate-linear map `L` applied to the
values conjugates and reflects the symbol of a Fourier multiplier: `T_m (L ∘ f) = L ∘ T_{m'} f`
for `m'(ξ) = conj (m (-ξ))`. -/
theorem fourierMultiplierCLM_conj_compLp {m m' : Lp ℂ ∞ (volume : Measure E)}
    (hm : ∀ᵐ ξ, m' ξ = conj (m (-ξ))) (L : F →L⋆[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    fourierMultiplierCLM G m (L.compLp f) = L.compLp (fourierMultiplierCLM F m' f) := by
  have hneg {P : E → Prop} (h : ∀ᵐ ξ, P ξ) : ∀ᵐ ξ : E, P (-ξ) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h
  have h : L.compLp (fourierMultiplierCLM F m' f) =
      𝓕⁻ (L.compLp (𝓕⁻ (fourierMultiplierCLM F m' f)) : Lp G 2 (volume : Measure E)) := by
    rw [fourierInv_conj_compLp, fourier_fourierInv_eq]
  rw [h, fourierMultiplierCLM_apply, fourier_conj_compLp]
  congr 1
  apply Lp.ext
  filter_upwards [coeFn_lpSMul (r := 2) m (L.compLp (𝓕⁻ f) : Lp G 2 (volume : Measure E)),
    L.coeFn_compLp (𝓕⁻ f), L.coeFn_compLp (𝓕⁻ (fourierMultiplierCLM F m' f)),
    coeFn_fourierInv f, coeFn_fourierInv (fourierMultiplierCLM F m' f),
    hneg (coeFn_lpSMul (r := 2) m' (𝓕 f)), hneg hm] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, Pi.smul_apply', h₂, h₃, h₄, h₅, fourier_fourierMultiplierCLM, h₆, Pi.smul_apply', h₇,
    map_smulₛₗ, Complex.conj_conj, neg_neg]

/-- Complex conjugation conjugates and reflects the symbol of a Fourier multiplier on `L²`:
`conj (T_m f) = T_{m'} (conj f)` for `m'(ξ) = conj (m (-ξ))`. In particular, if
`m (-ξ) = conj (m ξ)`, then `T_m` maps real functions to real functions. -/
theorem star_fourierMultiplierCLM_apply {m m' : Lp ℂ ∞ (volume : Measure E)}
    (hm : ∀ᵐ ξ, m' ξ = conj (m (-ξ))) (f : Lp ℂ 2 (volume : Measure E)) :
    star (fourierMultiplierCLM ℂ m f) = fourierMultiplierCLM ℂ m' (star f) := by
  have hstar (g : Lp ℂ 2 (volume : Measure E)) :
      (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.compLp g = star g := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLp
      (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap g, Lp.coeFn_star g] with x h₁ h₂
    simp [h₁, h₂]
  have h := fourierMultiplierCLM_conj_compLp hm
    (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap (star f)
  rw [hstar, hstar, star_star] at h
  rw [h, star_star]

end MeasureTheory.Lp
