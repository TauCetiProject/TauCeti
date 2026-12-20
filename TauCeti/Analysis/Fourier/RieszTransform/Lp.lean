/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.NormLowerBound
public import TauCeti.Analysis.Fourier.RieszTransform.DimensionLift
import TauCeti.Analysis.Fourier.RieszTransform.Rotations
import TauCeti.Analysis.Fourier.Multiplier.Integral
import TauCeti.Analysis.Fourier.Multiplier.L2

/-!
# Sharp Riesz multiplier bounds on Banach-valued Lp

Every unit-direction Riesz multiplier, with any nonnegative regularization parameter,
has exactly the line Hilbert multiplier norm on an arbitrary complex Banach space.
The norms are extended nonnegative reals, so the equality also applies when no bounded
extension exists. No UMD assumption on the Banach space is required.

The method of rotations gives the homogeneous upper bound with the norm of the direction
as a factor. Regularization in one extra dimension and removal of the unused frequency
give the regularized upper bound. Together with the lower bounds obtained by stretching
frequencies, these prove equality for unit directions. All estimates use the full inverse
Fourier core and include the endpoint exponents one and infinity.

On a complex Hilbert space and for `1 < p < ∞` these norms are finite: the Riesz multipliers
satisfy a multiplier bound linear in the norm of the direction
(`TauCeti.exists_fourierMultiplierBound_rieszSymbol`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5 (the method of rotations and regularized Riesz transforms).
-/

public noncomputable section

open MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

open Probability

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- The method of rotations transfers a line Hilbert multiplier bound to every Riesz
multiplier, with the norm of the direction as a factor. -/
theorem FourierMultiplierBound.riesz_of_hilbert (hp : 1 ≤ p)
    (h : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (v : V) :
    FourierMultiplierBound p
      (fun ξ : V ↦ rieszSymbol v ξ • ContinuousLinearMap.id ℂ X) (‖v‖₊ * C) := by
  let w (u : sphere (0 : V) 1) : ℝ :=
    ⟪v, (u : V)⟫ / sphereAbsMean (Module.finrank ℝ V)
  let m (u : sphere (0 : V) 1) (ξ : V) : X →L[ℂ] X :=
    (w u : ℂ) • (rieszSymbol (1 : ℝ) ⟪ξ, (u : V)⟫ • ContinuousLinearMap.id ℂ X)
  have hw : Integrable w (uniformSphereMeasure V) :=
    ((continuous_const.inner continuous_id).integrable_uniformSphereMeasure
      (E := V) (g := fun u ↦ ⟪v, u⟫)).div_const _
  have hm : StronglyMeasurable (Function.uncurry m) := by
    simp only [Function.uncurry_def, m, smul_smul]
    apply StronglyMeasurable.smul_const
    exact ((Complex.measurable_ofReal.comp
      ((continuous_const.inner continuous_subtypeVal).measurable.div_const _)).comp
        measurable_fst).stronglyMeasurable.mul
      ((measurable_rieszSymbol (1 : ℝ)).comp
        (continuous_snd.inner (continuous_subtypeVal.comp continuous_fst)).measurable
          |>.stronglyMeasurable)
  have hb (u : sphere (0 : V) 1) (ξ : V) : ‖m u ξ‖ ≤ |w u| := by
    simp only [m, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (by
      exact (mul_le_mul_of_nonneg_right
        (by simpa using norm_rieszSymbol_le (1 : ℝ) ⟪ξ, (u : V)⟫) (norm_nonneg _)).trans
          (by simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := X))))
  have havg := FourierMultiplierBound.integral (μ := uniformSphereMeasure V) hp hm hw.norm hb
    (C := fun u ↦ ‖(w u : ℂ)‖₊ * C) (D := ‖v‖₊ * C)
    (.of_forall fun u ↦ ((fourierMultiplierBound_comp_inner_iff
      (zero_lt_one.trans_le hp).ne' (by simp) _).mpr h).smul (w u : ℂ))
    (by
      simp only [ENNReal.coe_mul, Complex.nnNorm_real, ← eNorm_eq_nnNorm]
      rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hw]
      simp only [Real.norm_eq_abs, w, integral_abs_inner_div_sphereAbsMean,
        ofReal_norm, eNorm_eq_nnNorm, le_refl])
  have heq (ξ : V) : (∫ u, m u ξ ∂uniformSphereMeasure V) =
      rieszSymbol v ξ • ContinuousLinearMap.id ℂ X := by
    simp only [m, ← smul_assoc]
    rw [integral_smul_const]
    congr 1
    exact integral_inner_div_sphereAbsMean_smul_directionalHilbertSymbol v ξ
  simpa only [heq] using havg

/-- A line Hilbert multiplier bound also controls every nonnegatively regularized Riesz
multiplier, with the norm of the direction as a factor. -/
theorem FourierMultiplierBound.regularizedRiesz_of_hilbert (hp : 1 ≤ p)
    (h : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (a : ℝ≥0) (v : V) :
    FourierMultiplierBound p
      (fun ξ : V ↦ NNReal.regularizedRieszSymbol a v ξ • ContinuousLinearMap.id ℂ X)
      (‖v‖₊ * C) := by
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hR := h.riesz_of_hilbert hp (WithLp.toLp 2 (v, (0 : ℝ)))
  have hnorm : ‖WithLp.toLp 2 (v, (0 : ℝ))‖₊ = ‖v‖₊ := by
    exact WithLp.nnNorm_toLp_inl 2 V ℝ v
  rw [hnorm] at hR
  exact (hR.regularizedRiesz_prod_fst_of_riesz hp0 a v).of_prod_fst hp0

/-- Every nonnegative regularization of a unit-direction Riesz multiplier has exactly the
line Hilbert multiplier norm, on any complex Banach fibre. -/
theorem fourierMultiplierNorm_regularizedRiesz_eq_hilbert (hp : 1 ≤ p) (a : ℝ≥0)
    {v : V} (hv : ‖v‖ = 1) :
    fourierMultiplierNorm p
        (fun ξ : V ↦ NNReal.regularizedRieszSymbol a v ξ • ContinuousLinearMap.id ℂ X) =
      fourierMultiplierNorm p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) := by
  refine le_antisymm (le_fourierMultiplierNorm_iff.mpr fun C hC ↦ ?_)
    (fourierMultiplierNorm_hilbert_le_regularizedRiesz (zero_lt_one.trans_le hp).ne' a hv)
  have hv' : ‖v‖₊ = 1 := NNReal.coe_injective hv
  simpa only [hv', one_mul] using
    (hC.regularizedRiesz_of_hilbert hp a v).norm_le

/-- **M. Riesz's inequality in multiplier form.** On a complex Hilbert space `H` and for
`1 < p < ∞`, the Riesz multipliers have a Bochner `Lᵖ` multiplier bound that is linear in the
norm of the direction, with one constant for all directions. -/
theorem exists_fourierMultiplierBound_rieszSymbol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ v : V,
      FourierMultiplierBound p (fun ξ : V ↦ rieszSymbol v ξ • ContinuousLinearMap.id ℂ H)
        (C * ‖v‖₊) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨0, fun v ↦ ?_⟩
    have h0 : (fun ξ : V ↦ rieszSymbol v ξ • ContinuousLinearMap.id ℂ H) = 0 := by
      ext ξ
      simp [Subsingleton.elim v 0]
    rw [h0]
    exact fourierMultiplierBound_zero
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszTransform_le (E := V) (F := H) hp hp_top
  refine ⟨C, fun v ↦ ?_⟩
  have h := fourierMultiplierBound_smul_id_of_eLpNorm_fourierMultiplierCLM_le (H := H) hp_top
    (m := rieszSymbolLp v) (C := C * ‖v‖₊) fun f _ ↦ by
      simpa only [rieszTransform_def, ENNReal.coe_mul] using hC v f
  refine h.congr ?_
  filter_upwards [coeFn_rieszSymbolLp v] with ξ hξ
  rw [hξ]

end TauCeti
