/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.Analysis.PositiveDefinite.FourierAtom

/-!
# Fourier transforms of finite complex measures

The Fourier–Stieltjes transform of a finite complex measure is its integral against the
character `exp(-2πi⟪y, ξ⟫)`. It is continuous and bounded by total variation. Expressing it as a
Bochner integral against the polar density lets integral Fourier identities apply to measures
with atoms and to singular measures, as well as to integrable kernels.

## References

* W. Rudin, *Fourier Analysis on Groups*, Chapter 1.
-/

public section

open MeasureTheory MeasureTheory.VectorMeasure ContinuousLinearMap
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace MeasureTheory.VectorMeasure

/-- Fourier characters are integrable against a vector measure of finite variation. -/
theorem integrable_fourierChar {V E : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [NormedAddCommGroup E] (μ : VectorMeasure V E) [IsFiniteMeasure μ.variation] (ξ : V) :
    μ.Integrable (fun y ↦ (𝐞 (-⟪y, ξ⟫) : ℂ)) := by
  simpa only [VectorMeasure.Integrable, ← TauCeti.fourierAtom_eq_fourierChar] using
    TauCeti.integrable_fourierAtom μ.variation ξ

end MeasureTheory.VectorMeasure

namespace MeasureTheory.ComplexMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V]

/-- The Fourier–Stieltjes transform of a finite complex measure, with the negative-sign
`2π` convention. -/
noncomputable def fourier (μ : ComplexMeasure V) (ξ : V) : ℂ :=
  ∫ᵛ y, (𝐞 (-⟪y, ξ⟫) : ℂ) ∂[mul ℝ ℂ; μ]

/-- The defining character integral for the Fourier–Stieltjes transform. -/
theorem fourier_apply (μ : ComplexMeasure V) (ξ : V) :
    μ.fourier ξ = ∫ᵛ y, (𝐞 (-⟪y, ξ⟫) : ℂ) ∂[mul ℝ ℂ; μ] := (rfl)

/-- The zero-frequency value is the total mass. -/
@[simp]
theorem fourier_zero (μ : ComplexMeasure V) : μ.fourier 0 = μ Set.univ := by
  simp [fourier_apply, VectorMeasure.integral_const]

/-- The Fourier–Stieltjes transform of the zero measure vanishes. -/
@[simp]
theorem fourier_zero_measure : (0 : ComplexMeasure V).fourier = 0 := by
  ext ξ
  simp [fourier_apply, VectorMeasure.integral_zero_vectorMeasure]

/-- The Fourier–Stieltjes transform commutes with complex scalar multiplication. -/
@[simp]
theorem fourier_smul (μ : ComplexMeasure V) (c : ℂ) :
    (c • μ).fourier = c • μ.fourier := by
  ext ξ
  simp [fourier_apply, smul_eq_mul]

/-- The Fourier–Stieltjes transform commutes with negation. -/
@[simp]
theorem fourier_neg (μ : ComplexMeasure V) : (-μ).fourier = -μ.fourier := by
  ext ξ
  simp [fourier_apply, VectorMeasure.integral_neg_vectorMeasure]

/-- Conjugating a complex measure conjugates its transform and reverses frequency. -/
@[simp]
theorem fourier_mapRangeL_conj [OpensMeasurableSpace V] (μ : ComplexMeasure V) (ξ : V) :
    fourier (mapRangeL Complex.conjCLE.toContinuousLinearMap μ) ξ =
      star (μ.fourier (-ξ)) := by
  have hn (y : V) : Complex.conjCLE (𝐞 (-⟪y, ξ⟫) : ℂ) = (𝐞 ⟪y, ξ⟫ : ℂ) := by
    simp
  simpa only [fourier_apply, inner_neg_right, neg_neg,
    ContinuousLinearEquiv.coe_coe, hn, Complex.conjCLE_apply, starRingEnd_apply] using
    (map_integral_comp_eq_integral_mapRangeL μ (μ.integrable_fourierChar ξ)
      Complex.conjCLE.toContinuousLinearMap Complex.conjCLE.toContinuousLinearMap
      Complex.conjCLE.toContinuousLinearMap (B := mul ℝ ℂ) (B' := mul ℝ ℂ)
      (fun x y ↦ by simp)).symm

variable [BorelSpace V]

/-- The Fourier–Stieltjes transform is additive in the measure. -/
@[simp]
theorem fourier_add (μ ν : ComplexMeasure V) :
    (μ + ν).fourier = μ.fourier + ν.fourier := by
  ext ξ
  simp only [Pi.add_apply, fourier_apply]
  exact VectorMeasure.integral_add_vectorMeasure
    (Integrable.of_bound (by fun_prop) 1 (by simp))
    (Integrable.of_bound (by fun_prop) 1 (by simp))

/-- The Fourier–Stieltjes transform commutes with subtraction of measures. -/
@[simp]
theorem fourier_sub (μ ν : ComplexMeasure V) :
    (μ - ν).fourier = μ.fourier - ν.fourier := by
  simp [sub_eq_add_neg]

/-- The Fourier–Stieltjes transform is the Fourier integral of the polar density with
respect to total variation. -/
theorem fourier_eq_integral (μ : ComplexMeasure V) (ξ : V) :
    μ.fourier ξ = ∫ y, 𝐞 (-⟪y, ξ⟫) • μ.scalarRNDeriv μ.variation y ∂μ.variation := by
  rw [fourier_apply, VectorMeasure.integral_eq_integral_scalarRNDeriv μ μ.variation
    Measure.AbsolutelyContinuous.rfl]
  · simp [Circle.smul_def]
  · exact Integrable.of_bound (by fun_prop) 1 (by simp)

/-- The Fourier–Stieltjes transform of a finite complex measure is continuous. -/
@[fun_prop]
theorem continuous_fourier (μ : ComplexMeasure V) : Continuous μ.fourier := by
  have h := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (VectorMeasure.integrable_scalarRNDeriv μ μ.variation)
  exact h.congr (fun ξ ↦ (μ.fourier_eq_integral ξ).symm)

/-- The Fourier–Stieltjes transform is bounded pointwise by total variation. -/
theorem enorm_fourier_le (μ : ComplexMeasure V) (ξ : V) :
    ‖μ.fourier ξ‖ₑ ≤ μ.variation Set.univ := by
  rw [fourier_eq_integral]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  simpa only [← ofReal_norm, Circle.norm_smul] using
    VectorMeasure.lintegral_enorm_scalarRNDeriv μ μ.variation Measure.AbsolutelyContinuous.rfl

/-- The real-valued norm of the Fourier–Stieltjes transform is bounded pointwise by total
variation. -/
theorem norm_fourier_le (μ : ComplexMeasure V) (ξ : V) :
    ‖μ.fourier ξ‖ ≤ μ.variation.real Set.univ := by
  simpa only [Measure.real_def, toReal_eNorm] using
    ENNReal.toReal_mono (measure_ne_top μ.variation Set.univ) (μ.enorm_fourier_le ξ)

/-- Multiplication by a Fourier–Stieltjes transform preserves integrability of Banach-valued
frequency data, for any reference measure. -/
theorem integrable_fourier_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (μ : ComplexMeasure V) {ν : Measure V} {v : V → F} (hv : Integrable v ν) :
    Integrable (fun ξ ↦ μ.fourier ξ • v ξ) ν := by
  apply hv.bdd_smul (μ.variation.real Set.univ) μ.continuous_fourier.aestronglyMeasurable
  filter_upwards [] with ξ
  exact μ.norm_fourier_le ξ

end MeasureTheory.ComplexMeasure
