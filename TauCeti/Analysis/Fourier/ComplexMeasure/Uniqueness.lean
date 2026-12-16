/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ComplexMeasure.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Uniqueness of Fourier–Stieltjes transforms

The Fourier–Stieltjes transform determines a finite complex measure on a complete,
second-countable real inner product space. In particular this applies to every
finite-dimensional Euclidean space. This supplies uniqueness of the measure representing
a scalar convolution multiplier.

Conjugating a measure conjugates its Fourier transform and reverses frequency.
The real and imaginary parts therefore reduce uniqueness to signed measures, whose
Jordan parts are distinguished by Mathlib's uniqueness theorem for positive measures.

## References

* W. Rudin, *Fourier Analysis on Groups*, Chapter 1.
-/

public noncomputable section

open MeasureTheory MeasureTheory.VectorMeasure ContinuousLinearMap
open scoped FourierTransform RealInnerProductSpace

namespace MeasureTheory.ComplexMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Conjugating a complex measure conjugates its transform and reverses frequency. -/
@[simp]
theorem fourier_mapRangeL_conj (μ : ComplexMeasure V) (ξ : V) :
    fourier (mapRangeL Complex.conjCLE.toContinuousLinearMap μ) ξ =
      star (μ.fourier (-ξ)) := by
  have hi : μ.Integrable (fun y ↦ (𝐞 (-⟪y, ξ⟫) : ℂ)) :=
    Integrable.of_bound (by fun_prop) 1 (by simp)
  have hn (y : V) : Complex.conjCLE (𝐞 (-⟪y, ξ⟫) : ℂ) = (𝐞 ⟪y, ξ⟫ : ℂ) := by
    simp
  simpa only [fourier_apply, inner_neg_right, neg_neg,
    ContinuousLinearEquiv.coe_coe, hn, Complex.conjCLE_apply, starRingEnd_apply] using
    (map_integral_comp_eq_integral_mapRangeL μ hi
      Complex.conjCLE.toContinuousLinearMap Complex.conjCLE.toContinuousLinearMap
      Complex.conjCLE.toContinuousLinearMap (B := mul ℝ ℂ) (B' := mul ℝ ℂ)
      (fun x y ↦ by simp)).symm

variable [CompleteSpace V] [SecondCountableTopology V]

private theorem scalarMeasureOfReal_eq_zero_of_fourier_eq_zero (σ : SignedMeasure V)
    (h : fourier (scalarMeasureOfReal σ) = 0) : σ = 0 := by
  let j := σ.toJordanDecomposition
  have heq : j.posPart = j.negPart := by
    refine ext_of_integral_char_eq Real.continuous_fourierChar Real.fourierChar_ne_one
      (L := -(innerₗ V)) ?_ (by
        simpa only [LinearMap.neg_apply, innerₗ_apply_apply, Function.comp_def] using
          (continuous_neg.comp continuous_inner : Continuous fun p : V × V ↦ -⟪p.1, p.2⟫)) ?_
    · intro v hv
      exact neg_ne_zero.mpr (DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩)
    · intro ξ
      have hi (ν : Measure V) [IsFiniteMeasure ν] :
          ν.toSignedMeasure.Integrable (fun y ↦ (𝐞 (-⟪y, ξ⟫) : ℂ)) :=
        Integrable.of_bound (by fun_prop) 1 (by simp)
      have hn := congrFun h ξ
      rw [fourier_apply] at hn
      have hmap := map_integral_comp_eq_integral_mapRangeL σ
        (Integrable.of_bound (by fun_prop) 1 (by simp) :
          σ.Integrable (fun y ↦ (𝐞 (-⟪y, ξ⟫) : ℂ)))
        (ContinuousLinearMap.id ℝ ℂ) RCLike.ofRealCLM
        (ContinuousLinearMap.id ℝ ℂ) (B := (lsmul ℝ ℝ).flip) (B' := mul ℝ ℂ)
        (fun x y ↦ by simp [mul_comm])
      have hemb : mapRangeL (RCLike.ofRealCLM (K := ℂ)) σ = scalarMeasureOfReal σ := by
        ext s
        simp [mapRangeL]
      simp only [id_apply, hemb] at hmap
      rw [← hmap] at hn
      conv_lhs at hn => rw [← σ.toSignedMeasure_toJordanDecomposition]
      rw [JordanDecomposition.toSignedMeasure, integral_sub_vectorMeasure (hi _) (hi _),
        integral_toSignedMeasure, integral_toSignedMeasure] at hn
      simpa only [BoundedContinuousFunction.char_apply, LinearMap.neg_apply,
        innerₗ_apply_apply] using sub_eq_zero.mp hn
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

/-- On Euclidean space, equality almost everywhere of Fourier–Stieltjes symbols already
determines the finite complex measures. -/
@[simp]
theorem fourier_ae_eq_iff [FiniteDimensional ℝ V] {μ ν : ComplexMeasure V} :
    μ.fourier =ᵐ[volume] ν.fourier ↔ μ = ν := by
  rw [Continuous.ae_eq_iff_eq volume μ.continuous_fourier ν.continuous_fourier, fourier_inj]

end MeasureTheory.ComplexMeasure
