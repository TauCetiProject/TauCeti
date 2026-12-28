/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Characteristic
public import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Examples of characteristic and non-characteristic kernels

* The constant kernel `1` on `ℝ` is not characteristic: its spectral measure is `δ₀`. By the
  spectral form, its MMD between two laws is `0`.
* On the zero space every kernel is characteristic, also the kernel `0`, whose spectral measure `0`
  does not charge the whole space. So the Fourier criterion needs a nonzero space.
* The kernel `0` on `ℝ` is not characteristic, but it is given by Lebesgue measure in Lean, since
  the characteristic function of an infinite measure is `0` there. So the Fourier criterion needs a
  finite spectral measure.
* A characteristic kernel separates point masses: for the Gaussian kernel the MMD of `δ₀` and `δ₁`
  is not `0`.
-/

public section

open MeasureTheory TauCeti

namespace TauCeti.Examples.CharacteristicKernel

/-- The spectral measure of the kernel `1` is `δ₀`. -/
theorem one_spectral (x y : ℝ) :
    ((1 : ℝ) : ℂ) = charFun (Measure.dirac 0) (x - y) := by
  simp

/-- The MMD of the kernel `1` between two laws is `0`. -/
example (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (posSemidef_const_one (α := ℝ) (R := ℝ)).mmd μ ν = 0 := by
  rw [← sq_eq_zero_iff, posSemidef_const_one.mmd_sq_eq_integral_charFun one_spectral]
  simp

/-- The kernel `1` is not characteristic. -/
example : ¬ (posSemidef_const_one (α := ℝ) (R := ℝ)).IsCharacteristic := by
  rw [posSemidef_const_one.isCharacteristic_iff_isOpenPosMeasure one_spectral]
  intro h
  exact isOpen_Ioo.measure_ne_zero (Measure.dirac (0 : ℝ)) (U := Set.Ioo (1 : ℝ) 2)
    ⟨3 / 2, by norm_num, by norm_num⟩ (by simp)

/-- On the zero space the kernel `0` is characteristic, its spectral measure is `0`, and `0` does
not charge the nonempty open set `univ`. -/
example (hk : Matrix.PosSemidef (0 : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ)) :
    hk.IsCharacteristic ∧
      (∀ x y, (((0 : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ) x y : ℝ) : ℂ) =
        charFun (0 : Measure (EuclideanSpace ℝ (Fin 0))) (x - y)) ∧
      ¬ (0 : Measure (EuclideanSpace ℝ (Fin 0))).IsOpenPosMeasure := by
  refine ⟨hk.isCharacteristic_iff.mpr fun μ ν _ _ _ _ _ ↦ ?_, by simp, fun h ↦ ?_⟩
  · rw [Measure.eq_dirac_of_subsingleton μ 0, Measure.eq_dirac_of_subsingleton ν 0]
  · exact isOpen_univ.measure_ne_zero (0 : Measure (EuclideanSpace ℝ (Fin 0)))
      Set.univ_nonempty (by simp)

/-- For Lebesgue measure on `ℝ`, which is infinite, `charFun` is `0`, so the kernel `0` satisfies
the spectral equation; Lebesgue measure charges every nonempty open set, but the kernel `0` is not
characteristic. -/
example (hk : Matrix.PosSemidef (0 : ℝ → ℝ → ℝ)) :
    (∀ x y, (((0 : ℝ → ℝ → ℝ) x y : ℝ) : ℂ) = charFun (volume : Measure ℝ) (x - y)) ∧
      (volume : Measure ℝ).IsOpenPosMeasure ∧ ¬ hk.IsCharacteristic := by
  refine ⟨fun x y ↦ ?_, inferInstance, fun h ↦ ?_⟩
  · simp [charFun_of_not_isFiniteMeasure (not_isFiniteMeasure_iff.mpr Real.volume_univ)]
  · have hz (x y : ℝ) : (((0 : ℝ → ℝ → ℝ) x y : ℝ) : ℂ) = charFun (0 : Measure ℝ) (x - y) := by
      simp
    have := (hk.isCharacteristic_iff_isOpenPosMeasure hz).mp h
    exact isOpen_univ.measure_ne_zero (0 : Measure ℝ) Set.univ_nonempty (by simp)

/-- The Gaussian kernel `exp (-‖x - y‖²)` separates `δ₀` and `δ₁`. -/
example : (posSemidef_exp_neg_mul_sq_norm (V := ℝ) zero_le_one).mmd (Measure.dirac 0)
    (Measure.dirac 1) ≠ 0 := by
  rw [ne_eq, (isCharacteristic_exp_neg_mul_sq_norm zero_lt_one).mmd_eq_zero_iff
    (integrable_kolmogorovFeature_exp_neg_mul_sq_norm zero_le_one _)
    (integrable_kolmogorovFeature_exp_neg_mul_sq_norm zero_le_one _)]
  simp [dirac_eq_dirac_iff]

end TauCeti.Examples.CharacteristicKernel
