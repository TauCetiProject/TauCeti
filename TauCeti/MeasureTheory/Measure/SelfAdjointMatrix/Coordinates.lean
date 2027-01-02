/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.IntegralUnique

/-!
# Independent coordinates for the measure on self-adjoint matrices

The coordinate measure becomes product volume in the real diagonal and strict upper
coordinates. This lets one integrate in triangular coordinates by Fubini, uniformly over
real and complex matrices. For any nonnegative rate `b`, the Gaussian integral over the strict upper
entries is `(π / b) ^ (d m (m - 1) / 4)`, where `d` is the real dimension of the field.
It gives the off-diagonal factor in cone integrals and follows from
`GaussianFourier.integral_rexp_neg_mul_sq_norm`.
-/

public section

noncomputable section

open MeasureTheory Module Real
open scoped ENNReal TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {m : ℕ}

/-- Gaussian integral over the `d m (m - 1) / 2` independent real components of the strict
upper entries, where `d` is the real dimension of `𝕜`. At rate zero in positive dimension,
the integral is zero by the convention for nonintegrable functions. -/
theorem integral_gaussian_finStrictUpper {b : ℝ} (hb : 0 ≤ b) :
    ∫ y : FinStrictUpper m → 𝕜, exp (-b * ∑ ij, ‖y ij‖ ^ 2) =
      (π / b) ^ (finrank ℝ 𝕜 * (m : ℝ) * (m - 1) / 4) := by
  have h : ∫ t : 𝕜, exp (-b * ‖t‖ ^ 2) = (π / b) ^ ((finrank ℝ 𝕜 : ℝ) / 2) := by
    rcases hb.eq_or_lt with rfl | hb
    · have hd : 0 < (finrank ℝ 𝕜 : ℝ) / 2 :=
        div_pos (Nat.cast_pos.mpr Module.finrank_pos) two_pos
      simp [integral_const, measureReal_def, Real.zero_rpow hd.ne']
    exact GaussianFourier.integral_rexp_neg_mul_sq_norm hb
  simp_rw [Finset.mul_sum, exp_sum]
  rw [integral_fintype_prod_volume_eq_pow (fun t : 𝕜 ↦ exp (-b * ‖t‖ ^ 2)),
    h, ← Real.rpow_mul_natCast (by positivity),
    card_finStrictUpper, Nat.cast_choose_two ℝ]
  congr 1
  ring

private theorem integral_gaussian_selfAdjointCoordinates_symm :
    ∫ x : SelfAdjointCoordinates m 𝕜, exp (-π * ‖selfAdjointCoordinates.symm x‖ ^ 2) =
      2 ^ (-(finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4)) := by
  have h (x : SelfAdjointCoordinates m 𝕜) :
      exp (-π * ‖selfAdjointCoordinates.symm x‖ ^ 2) =
        (∏ i, exp (-π * x.1 i ^ 2)) * exp (-(2 * π) * ∑ ij, ‖x.2 ij‖ ^ 2) := by
    rw [norm_sq_selfAdjointCoordinates_symm, ← exp_sum, ← exp_add, ← Finset.mul_sum]
    congr 1
    ring
  simp_rw [h]
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun y : Fin m → ℝ ↦ ∏ i, exp (-π * y i ^ 2))
    (fun z : FinStrictUpper m → 𝕜 ↦ exp (-(2 * π) * ∑ ij, ‖z ij‖ ^ 2)),
    integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ exp (-π * t ^ 2)),
    integral_gaussian_finStrictUpper (by positivity)]
  have hπ : π / (2 * π) = 2⁻¹ := by field_simp
  rw [integral_gaussian]
  simp [hπ, pi_pos.ne', Real.inv_rpow, Real.rpow_neg]

/-- Reconstructing a self-adjoint matrix from its real diagonal and strict upper entries
carries product Lebesgue measure to `coordVolume`. -/
theorem measurePreserving_selfAdjointCoordinates_symm :
    MeasurePreserving selfAdjointCoordinates.symm volume (coordVolume 𝕜 m) := by
  let e := (selfAdjointCoordinates (n := m) (𝕜 := 𝕜)).symm
  let μ := volume.map e
  let ν := coordVolume 𝕜 m
  have hv : (volume : Measure (SelfAdjointCoordinates m 𝕜)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin m → ℝ))
      (volume : Measure (FinStrictUpper m → 𝕜))
  have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let f := fun X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦ exp (-π * ‖X‖ ^ 2)
  have hν : ∫ X, f X ∂ν = 2 ^ (-(finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4)) := by
    dsimp only [ν, f]
    rw [coordVolume_def, integral_smul_measure,
      GaussianFourier.integral_rexp_neg_mul_sq_norm pi_pos, div_self pi_pos.ne',
      Real.one_rpow, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  have hμ : ∫ X, f X ∂μ = ∫ X, f X ∂ν := by
    rw [hν]
    have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    unfold μ
    rw [he.integral_map]
    exact integral_gaussian_selfAdjointCoordinates_symm
  have hpos : 0 < ∫ X, f X ∂ν := by rw [hν]; positivity
  exact ⟨e.continuous.measurable, Measure.eq_addHaar_of_integral_eq hμ hpos.ne'⟩

/-- Reading off the real diagonal and strict upper entries sends `coordVolume` to product
Lebesgue measure. -/
theorem measurePreserving_selfAdjointCoordinates :
    MeasurePreserving selfAdjointCoordinates (coordVolume 𝕜 m) volume :=
  MeasurePreserving.symm selfAdjointCoordinates.symm.toHomeomorph.toMeasurableEquiv
    measurePreserving_selfAdjointCoordinates_symm

end TauCeti.SelfAdjointMatrix
