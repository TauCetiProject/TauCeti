/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import TauCeti.Analysis.Fourier.Archimedean.PontryaginDual
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Fourier analysis on the imaginary dual

Following Nelson and Venkatesh, *The orbit method and analysis of automorphic forms*,
§2.1, the character associated to an imaginary covector `ξ` is `x ↦ exp (ξ x)`,
and this **positive** sign is used in transforming functions to symbols. In particular,
the kernel used to quantize a symbol is its **negative**-sign transform.

* `ImaginaryDual.ofInner` is the frequency coordinate `η ↦ 2πi⟪η, ·⟫`.
* `ImaginaryDual.pontryaginDualEquiv` identifies imaginary covectors with characters
  as topological groups, using `Real.fourierCharPairingContinuousMulEquiv`.
* `ImaginaryDual.fourierCLE` transports `FourierTransform.fourierCLE` in the reverse
  direction. Its two integral formulas use Lebesgue measure and its pushforward
  `ImaginaryDual.dualMeasure`, with no additional scalar in Fourier inversion.
-/

public section

noncomputable section

open MeasureTheory Multiplicative
open scoped Real RealInnerProductSpace FourierTransform SchwartzMap

namespace TauCeti

/-- The imaginary dual of a real normed space. The pairing `ξ x` with values in `iℝ`
is the continuous real bilinear evaluation `ContinuousLinearMap.apply ℝ (↥Complex.reLm.ker)`
with arguments `x` and `ξ`, in that order. -/
abbrev ImaginaryDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] ↥Complex.reLm.ker

namespace ImaginaryDual

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Coordinates

variable [CompleteSpace E]

/-- The `2π`-normalized Riesz coordinate on the imaginary dual. -/
def ofInner : E ≃L[ℝ] ImaginaryDual E :=
  let axis : ℝ ≃ₗ[ℝ] ↥Complex.reLm.ker :=
    { toFun := fun t ↦ ⟨t • Complex.I, by simp [Complex.real_smul]⟩
      map_add' := fun t u ↦ Subtype.ext (add_smul t u Complex.I)
      map_smul' := fun t u ↦ Subtype.ext (smul_smul t u Complex.I).symm
      invFun := fun z ↦ z.val.im
      left_inv := by intro t; simp [Complex.real_smul]
      right_inv := by
        intro z
        have hz : z.val.re = 0 := z.property
        apply Subtype.ext
        simpa [hz, Complex.real_smul] using Complex.re_add_im z.val }
  let scale := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * π) (by positivity))
  (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.refl ℝ E).arrowCongr (scale.trans axis.toContinuousLinearEquiv))

variable {E}

/-- Evaluation in the normalized frequency coordinate. -/
@[simp]
theorem ofInner_apply_apply (η x : E) :
    (ofInner E η x : ℂ) = ↑(2 * π * ⟪η, x⟫) * Complex.I := by
  calc
    _ = (⟪η, x⟫ * (2 * π)) • Complex.I := (rfl)
    _ = _ := by rw [mul_comm ⟪η, x⟫, Complex.real_smul]

/-- Extract the real frequency pairing from an imaginary covector. -/
theorem inner_ofInner_symm (ξ : ImaginaryDual E) (x : E) :
    ⟪(ofInner E).symm ξ, x⟫ = (ξ x : ℂ).im / (2 * π) := by
  obtain ⟨η, rfl⟩ := (ofInner E).surjective ξ
  rw [ContinuousLinearEquiv.symm_apply_apply, ofInner_apply_apply]
  simp [mul_comm (2 * π), Real.pi_ne_zero]

end Coordinates

variable [FiniteDimensional ℝ E]

section Characters

/-- Exponentiation identifies the imaginary dual with the Pontryagin dual of the
additive group, equipped with its compact-open topology. -/
def pontryaginDualEquiv : Multiplicative (ImaginaryDual E) ≃ₜ* PontryaginDual (Multiplicative E) :=
  letI : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  (ofInner E).symm.toContinuousAddEquiv.toMultiplicative.trans
    (Real.fourierCharPairingContinuousMulEquiv (innerₗ E) nondegenerate_inner.2.flip_injective)

variable {E}

/-- The character of `ξ` has value `exp (ξ x)` at `x`. -/
@[simp]
theorem pontryaginDualEquiv_apply_apply (ξ : ImaginaryDual E) (x : E) :
    (pontryaginDualEquiv E (ofAdd ξ) (ofAdd x) : ℂ) = Complex.exp (ξ x) := by
  obtain ⟨η, rfl⟩ := (ofInner E).surjective ξ
  rw [ofInner_apply_apply, real_inner_comm x η]
  simp [pontryaginDualEquiv, Real.fourierCharPairingContinuousMulEquiv_apply_apply,
    Real.fourierChar_apply]

end Characters

variable [MeasurableSpace E] [BorelSpace E]

/-- The Haar measure on imaginary covectors dual to inner-product volume on `E`. -/
def dualMeasure : Measure (ImaginaryDual E) := volume.map (ofInner E)

/-- In frequency coordinates the dual measure is Lebesgue measure. -/
theorem dualMeasure_eq_map : dualMeasure E = volume.map (ofInner E) := (rfl)

instance : (dualMeasure E).IsAddHaarMeasure := by
  rw [dualMeasure_eq_map]
  infer_instance

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Fourier transformation from Schwartz functions to Schwartz symbols on the
imaginary dual. The inverse takes a symbol to its convolution kernel. -/
def fourierCLE : 𝓢(E, F) ≃L[ℂ] 𝓢(ImaginaryDual E, F) :=
  (FourierTransform.fourierCLE ℂ 𝓢(E, F)).symm.trans <|
    .ofContinuousLinearMap (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofInner E).symm)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofInner E))
      (by ext f x; simp) (by ext f x; simp)

variable {E F}

-- Keep the two bundled coordinate formulas out of the simp set so that an equivalence
-- next to its inverse cancels before either is expanded into a coordinate change.

/-- The transform to symbols is the pullback of Mathlib's inverse transform along
the map from imaginary covectors to frequencies. -/
theorem fourierCLE_apply (f : 𝓢(E, F)) :
    fourierCLE E F f = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofInner E).symm (𝓕⁻ f) :=
  (rfl)

/-- In the `η`-coordinate the transform to symbols is Mathlib's inverse transform. -/
@[simp]
theorem fourierCLE_apply_ofInner (f : 𝓢(E, F)) (η : E) :
    fourierCLE E F f (ofInner E η) = 𝓕⁻ f η := by
  simp [fourierCLE_apply]

/-- The kernel of a symbol is Mathlib's forward transform of the symbol in
frequency coordinates. -/
theorem fourierCLE_symm_apply (a : 𝓢(ImaginaryDual E, F)) :
    (fourierCLE E F).symm a = 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofInner E) a) :=
  (rfl)

/-- The positive-sign Fourier integral of a Schwartz function. -/
theorem fourierCLE_apply_eq_integral (f : 𝓢(E, F)) (ξ : ImaginaryDual E) :
    fourierCLE E F f ξ = ∫ x, Complex.exp (ξ x) • f x := by
  obtain ⟨η, rfl⟩ := (ofInner E).surjective ξ
  rw [fourierCLE_apply_ofInner, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [ofInner_apply_apply, real_inner_comm η]

/-- The negative-sign Fourier integral of a Schwartz symbol, with respect to the
measure dual to Lebesgue measure. -/
theorem fourierCLE_symm_apply_eq_integral (a : 𝓢(ImaginaryDual E, F)) (x : E) :
    (fourierCLE E F).symm a x = ∫ ξ, Complex.exp (-(ξ x : ℂ)) • a ξ ∂dualMeasure E := by
  have he : MeasurableEmbedding (ofInner E) := (ofInner E).toHomeomorph.measurableEmbedding
  rw [fourierCLE_symm_apply, SchwartzMap.fourier_coe, Real.fourier_eq', dualMeasure_eq_map,
    he.integral_map]
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ofInner_apply_apply, neg_mul, Complex.ofReal_neg]

end ImaginaryDual

end TauCeti
