/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ComplexMeasure.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Uniqueness of Fourier–Stieltjes transforms

The Fourier–Stieltjes transform determines a finite complex measure on a complete,
second-countable real inner product space. In particular this applies to every
finite-dimensional Euclidean space. This supplies uniqueness of the measure representing
a scalar convolution multiplier.

Conjugating a measure conjugates its Fourier transform and reverses frequency.
The real and imaginary parts therefore reduce uniqueness to signed measures, whose
Jordan parts are distinguished by Mathlib's uniqueness theorem for positive measures.

For integrable complex densities on arbitrary measure spaces, mapped into any second-countable
real inner product space by almost everywhere measurable maps `φ` and `ψ`, this gives
`MeasureTheory.setIntegral_preimage_eq_of_forall_integral_fourierChar`: if the integrals of the
characters composed with `φ` and `ψ` against the two densities agree, the densities have the same
integral over the preimages of every measurable set.

## References

* W. Rudin, *Fourier Analysis on Groups*, Chapter 1.
-/

public noncomputable section

open MeasureTheory MeasureTheory.VectorMeasure ContinuousLinearMap
open scoped FourierTransform RealInnerProductSpace

namespace MeasureTheory.ComplexMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable [CompleteSpace V] [SecondCountableTopology V]

private theorem scalarMeasureOfReal_eq_zero_of_fourier_eq_zero (σ : SignedMeasure V)
    (h : fourier (scalarMeasureOfReal σ) = 0) : σ = 0 := by
  let j := σ.toJordanDecomposition
  have heq : j.posPart = j.negPart := by
    refine TauCeti.Measure.ext_of_forall_integral_fourierAtom_eq fun ξ ↦ ?_
    have hn := congrFun h ξ
    rw [fourier_apply] at hn
    have hmap := map_integral_comp_eq_integral_mapRangeL σ
      (σ.integrable_fourierChar ξ)
      (ContinuousLinearMap.id ℝ ℂ) RCLike.ofRealCLM
      (ContinuousLinearMap.id ℝ ℂ) (B := (lsmul ℝ ℝ).flip) (B' := mul ℝ ℂ)
      (fun x y ↦ by simp [mul_comm])
    have hemb : mapRangeL (RCLike.ofRealCLM (K := ℂ)) σ = scalarMeasureOfReal σ := by
      ext s
      simp [mapRangeL]
    simp only [id_apply, hemb] at hmap
    rw [← hmap] at hn
    conv_lhs at hn => rw [← σ.toSignedMeasure_toJordanDecomposition]
    rw [JordanDecomposition.toSignedMeasure, integral_sub_vectorMeasure
      (j.posPart.toSignedMeasure.integrable_fourierChar ξ)
      (j.negPart.toSignedMeasure.integrable_fourierChar ξ),
      integral_toSignedMeasure, integral_toSignedMeasure] at hn
    simpa only [TauCeti.fourierAtom_eq_fourierChar] using sub_eq_zero.mp hn
  calc
    σ = j.toSignedMeasure := σ.toSignedMeasure_toJordanDecomposition.symm
    _ = 0 := by simp [JordanDecomposition.toSignedMeasure, heq]

private theorem scalarMeasureRealPart_eq_zero_of_fourier_eq_zero (μ : ComplexMeasure V)
    (h : μ.fourier = 0) : scalarMeasureRealPart μ = 0 := by
  apply scalarMeasureOfReal_eq_zero_of_fourier_eq_zero
  have hc : fourier (mapRangeL Complex.conjCLE.toContinuousLinearMap μ) = 0 := by
    ext ξ
    simp [h]
  have heq : scalarMeasureOfReal (scalarMeasureRealPart μ) +
      scalarMeasureOfReal (scalarMeasureRealPart μ) =
        μ + mapRangeL Complex.conjCLE.toContinuousLinearMap μ := by
    ext s
    apply Complex.ext <;> simp [mapRangeL]
  ext ξ
  have hh := congrArg (fun η : ComplexMeasure V ↦ η.fourier ξ) heq
  simpa only [fourier_add, Pi.add_apply, h, hc, Pi.zero_apply, zero_add,
    add_self_eq_zero] using hh

/-- A finite complex measure has zero Fourier–Stieltjes transform exactly when it is zero. -/
@[simp]
theorem fourier_eq_zero {μ : ComplexMeasure V} : μ.fourier = 0 ↔ μ = 0 := by
  constructor
  · intro h
    have hre := scalarMeasureRealPart_eq_zero_of_fourier_eq_zero μ h
    have him := scalarMeasureRealPart_eq_zero_of_fourier_eq_zero (-Complex.I • μ)
      (by simp [fourier_smul, h])
    ext s
    apply Complex.ext
    · simpa [scalarMeasureRealPart_apply] using congrArg (fun σ : SignedMeasure V ↦ σ s) hre
    · simpa [scalarMeasureRealPart_apply, Complex.mul_re] using
        congrArg (fun σ : SignedMeasure V ↦ σ s) him
  · rintro rfl
    exact fourier_zero_measure

/-- The Fourier–Stieltjes transform uniquely determines a finite complex measure. -/
theorem fourier_injective : Function.Injective (fourier (V := V)) := by
  intro μ ν h
  apply sub_eq_zero.mp
  apply fourier_eq_zero.mp
  simp [fourier_sub, h]

/-- Two finite complex measures have the same transform exactly when they are equal. -/
@[simp]
theorem fourier_inj {μ ν : ComplexMeasure V} : μ.fourier = ν.fourier ↔ μ = ν :=
  fourier_injective.eq_iff

/-- Equality of Fourier–Stieltjes transforms almost everywhere for a measure positive on
nonempty open sets determines the finite complex measures. -/
@[simp]
theorem fourier_ae_eq_iff {ρ : Measure V} [ρ.IsOpenPosMeasure] {μ ν : ComplexMeasure V} :
    μ.fourier =ᵐ[ρ] ν.fourier ↔ μ = ν := by
  rw [Continuous.ae_eq_iff_eq ρ μ.continuous_fourier ν.continuous_fourier, fourier_inj]

end MeasureTheory.ComplexMeasure

namespace MeasureTheory

variable {X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- The Fourier–Stieltjes transform of the image under a measurable map `φ` of the complex measure
with density `f` is the integral of the characters composed with `φ` against `f`. If `f` is not
integrable, both sides are `0`. -/
theorem ComplexMeasure.fourier_map_withDensityᵥ [OpensMeasurableSpace V] {μ : Measure X}
    {f : X → ℂ} {φ : X → V} (hφ : Measurable φ) (ξ : V) :
    ComplexMeasure.fourier ((μ.withDensityᵥ f).map φ) ξ =
      ∫ x, (𝐞 (-⟪φ x, ξ⟫) : ℂ) * f x ∂μ := by
  have hc : Continuous fun y : V ↦ (𝐞 (-⟪y, ξ⟫) : ℂ) := by fun_prop
  by_cases hf : Integrable f μ
  · rw [ComplexMeasure.fourier_apply, VectorMeasure.integral_map hφ hc.aestronglyMeasurable
      (VectorMeasure.integrable_withDensityᵥ_of_bound
        (hc.measurable.comp hφ).aestronglyMeasurable 1 (.of_forall fun x ↦ by simp)),
      VectorMeasure.integral_mul_withDensityᵥ hf]
  · have hc' : Continuous fun y : V ↦ (𝐞 ⟪y, ξ⟫ : ℂ) := by fun_prop
    rw [withDensityᵥ_of_not_integrable hf, VectorMeasure.map_zero,
      ComplexMeasure.fourier_zero_measure, Pi.zero_apply, integral_undef fun h ↦ hf ?_]
    -- Multiply back by the inverse character.
    refine (h.bdd_mul (c := 1) (hc'.measurable.comp hφ).aestronglyMeasurable
      (.of_forall fun x ↦ by simp)).congr (.of_forall fun x ↦ ?_)
    simp [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]

/-- **Uniqueness of Fourier integrals of densities.** Let `f` and `g` be integrable complex
functions on two measure spaces, and `φ`, `ψ` almost everywhere measurable maps to a
second-countable real inner product space `V`. If the integrals of `e^{-2πi⟪φ x, ξ⟫} f(x)` and
`e^{-2πi⟪ψ y, ξ⟫} g(y)` agree for every `ξ`, then `f` and `g` have the same integral over the
preimages of every measurable subset of `V`. -/
theorem setIntegral_preimage_eq_of_forall_integral_fourierChar [BorelSpace V]
    [SecondCountableTopology V] {μ : Measure X} {ν : Measure Y} {f : X → ℂ} {g : Y → ℂ}
    (hf : Integrable f μ) (hg : Integrable g ν) {φ : X → V} {ψ : Y → V} (hφ : AEMeasurable φ μ)
    (hψ : AEMeasurable ψ ν)
    (h : ∀ ξ, ∫ x, (𝐞 (-⟪φ x, ξ⟫) : ℂ) * f x ∂μ = ∫ y, (𝐞 (-⟪ψ y, ξ⟫) : ℂ) * g y ∂ν)
    {s : Set V} (hs : MeasurableSet s) :
    ∫ x in φ ⁻¹' s, f x ∂μ = ∫ y in ψ ⁻¹' s, g y ∂ν := by
  -- The uniqueness theorem needs a complete space, so pass to the completion of `V`.
  borelize (UniformSpace.Completion V)
  have : SecondCountableTopology (UniformSpace.Completion V) :=
    UniformSpace.secondCountable_of_separable _
  have hcoe : Measurable ((↑) : V → UniformSpace.Completion V) :=
    (UniformSpace.Completion.continuous_coe V).measurable
  have hφ' := hcoe.comp hφ.measurable_mk
  have hψ' := hcoe.comp hψ.measurable_mk
  have heq : (μ.withDensityᵥ f).map (UniformSpace.Completion.coe' ∘ hφ.mk φ) =
      (ν.withDensityᵥ g).map (UniformSpace.Completion.coe' ∘ hψ.mk ψ) := by
    refine ComplexMeasure.fourier_injective ?_
    -- Both transforms are continuous, and they agree on the dense subspace `V`.
    refine Continuous.ext_on (UniformSpace.Completion.denseRange_coe (X := V))
      (ComplexMeasure.continuous_fourier _) (ComplexMeasure.continuous_fourier _) ?_
    rintro _ ⟨ξ, rfl⟩
    rw [ComplexMeasure.fourier_map_withDensityᵥ hφ', ComplexMeasure.fourier_map_withDensityᵥ hψ']
    simp only [Function.comp_apply, UniformSpace.Completion.inner_coe]
    refine Eq.trans (integral_congr_ae ?_) ((h ξ).trans (integral_congr_ae ?_))
    · filter_upwards [hφ.ae_eq_mk] with x hx
      rw [hx]
    · filter_upwards [hψ.ae_eq_mk] with y hy
      rw [hy]
  -- A Borel set of `V` is the trace of a Borel set of the completion.
  obtain ⟨t, ht, rfl⟩ : ∃ t, MeasurableSet t ∧ ((↑) : V → UniformSpace.Completion V) ⁻¹' t = s := by
    rwa [BorelSpace.measurable_eq (X := V),
      ← (UniformSpace.Completion.isUniformInducing_coe V).isInducing.comap_borel,
      ← BorelSpace.measurable_eq (X := UniformSpace.Completion V)] at hs
  have hset := congrArg (fun κ : ComplexMeasure (UniformSpace.Completion V) ↦ κ t) heq
  simp only [VectorMeasure.map_apply _ hφ' ht, VectorMeasure.map_apply _ hψ' ht,
    withDensityᵥ_apply hf (hφ' ht), withDensityᵥ_apply hg (hψ' ht)] at hset
  exact (setIntegral_congr_set (hφ.ae_eq_mk.preimage (UniformSpace.Completion.coe' ⁻¹' t))).trans
    (hset.trans (setIntegral_congr_set
      (hψ.ae_eq_mk.symm.preimage (UniformSpace.Completion.coe' ⁻¹' t))))

end MeasureTheory
