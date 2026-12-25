/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Inversion
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Lebesgue
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
import Mathlib.Data.Nat.Choose.Cast

/-!
# Coordinate measure and the invariant measure on the cone of positive definite matrices

Let `𝕜` be `ℝ` or `ℂ`. The real vector space of self-adjoint `m × m` matrices over `𝕜` has the
independent real coordinates given by the diagonal entries and the real (and imaginary) parts of
the entries on one side of the diagonal. This file defines, for both fields at once, the Lebesgue
measure `dX` of these coordinates, `TauCeti.SelfAdjointMatrix.coordVolume`, and the measure
`d_*X = (det X) ^ (-h) dX` on the cone of positive definite matrices,
`TauCeti.SelfAdjointMatrix.invMeasure`, where `h = 1 + dim_ℝ 𝕜 / 2 * (m - 1)`. The latter is
invariant under the congruences `X ↦ C * X * Cᴴ` by invertible `C` and under `X ↦ X⁻¹`.

The coordinate measure is the trace-form volume divided by `2 ^ ((n - m) / 2)`, with `n` the
real dimension of the space, because each coordinate off the diagonal has length `√2` in the trace
form. Over `ℝ` and `ℂ` it is the product measure in coordinates that Tau Ceti already has,
`TauCeti.symmetricLebesgue` and `TauCeti.hermitianLebesgue`.

## Main definitions

* `TauCeti.SelfAdjointMatrix.coneDim`: the real dimension of the space, as a real number.
* `TauCeti.SelfAdjointMatrix.coordVolume`: coordinate Lebesgue measure.
* `TauCeti.SelfAdjointMatrix.invMeasure`: the invariant measure on the cone.

## Main results

* `TauCeti.SelfAdjointMatrix.coneDim_real`, `TauCeti.SelfAdjointMatrix.coneDim_complex`: the
  dimension over each field.
* `TauCeti.SelfAdjointMatrix.coordVolume_real`, `TauCeti.SelfAdjointMatrix.coordVolume_complex`:
  comparison with the measures defined by coordinates over each field.
* `TauCeti.SelfAdjointMatrix.lintegral_invMeasure`: lower integrals for the invariant measure.
* `TauCeti.SelfAdjointMatrix.measurePreserving_selfAdjointConjugate_invMeasure`,
  `TauCeti.SelfAdjointMatrix.measurePreserving_hermInv_invMeasure`: the invariance.

## References

* J. Faraut, A. Korányi, *Analysis on Symmetric Cones*, Oxford University Press, 1994.
* C. S. Herz, *Bessel functions of matrix argument*, Annals of Mathematics 61 (1955), §1, p. 478.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Section 2.1.
-/

public section

noncomputable section

open MeasureTheory Module Matrix
open scoped ENNReal ComplexOrder TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable (𝕜 : Type*) [RCLike 𝕜] (m : ℕ)

/-- The number `m + θ m (m - 1)`, which is the real dimension of the space of self-adjoint `m × m`
matrices over `𝕜`: see `finrank_eq_coneDim`. -/
def coneDim : ℝ := m + theta 𝕜 * m * (m - 1)

/-- The defining formula of `coneDim`. -/
theorem coneDim_def : coneDim 𝕜 m = m + theta 𝕜 * m * (m - 1) :=
  (rfl)

/-- Over the real numbers the dimension is `m (m + 1) / 2`. -/
@[simp]
theorem coneDim_real : coneDim ℝ m = m * (m + 1) / 2 := by
  rw [coneDim_def, theta_real]
  ring

/-- Over the complex numbers the dimension is `m ^ 2`. -/
@[simp]
theorem coneDim_complex : coneDim ℂ m = m ^ 2 := by
  rw [coneDim_def, theta_complex]
  ring

/-- The dimension is `m` times the exponent `h`. -/
theorem coneDim_eq_mul_dimDivRank : coneDim 𝕜 m = m * dimDivRank 𝕜 m := by
  rw [coneDim_def, dimDivRank_def]
  ring

/-- `coneDim 𝕜 m` is the real dimension of the space of self-adjoint `m × m` matrices over `𝕜`. -/
theorem finrank_eq_coneDim :
    (finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ) = coneDim 𝕜 m := by
  have h : (m.choose 2 : ℝ) = m * (m - 1) / 2 := Nat.cast_choose_two ℝ m
  rw [selfAdjointCoordinates.toLinearEquiv.finrank_eq, coneDim_def, theta_def, finrank_prod,
    finrank_pi, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, card_finStrictUpper,
    Fintype.card_fin, smul_eq_mul]
  push_cast
  rw [h]
  ring

variable {𝕜 m} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

variable (𝕜 m) in
/-- Coordinate Lebesgue measure `dX` on the self-adjoint `m × m` matrices over `𝕜`: the product of
Lebesgue measures in the diagonal entries and in the real and imaginary parts of the entries on one
side of the diagonal. It is defined as the trace-form volume divided by
`2 ^ ((coneDim 𝕜 m - m) / 2)`; see `coordVolume_real` and `coordVolume_complex`. -/
def coordVolume : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  ENNReal.ofReal (2 ^ (-(coneDim 𝕜 m - m) / 2)) • volume

/-- The defining formula of `coordVolume`. -/
theorem coordVolume_def :
    coordVolume 𝕜 m = ENNReal.ofReal (2 ^ (-(coneDim 𝕜 m - m) / 2)) • volume :=
  (rfl)

/-- Over `ℝ`, `coordVolume` is the Lebesgue measure of the entries on and above the
diagonal. -/
theorem coordVolume_real : coordVolume ℝ m = symmetricLebesgue m := by
  have h : (2 : ℝ) ^ (-(coneDim ℝ m - m) / 2) * 2 ^ ((m : ℝ) * (m - 1) / 4) = 1 := by
    rw [← Real.rpow_add two_pos, show -(coneDim ℝ m - m) / 2 + (m : ℝ) * (m - 1) / 4 = 0 by
      rw [coneDim_real]; ring, Real.rpow_zero]
  rw [coordVolume_def, volume_symmetricMatrix_eq_smul_symmetricLebesgue, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), h, ENNReal.ofReal_one, one_smul]

/-- Over `ℂ`, `coordVolume` is the Lebesgue measure of the diagonal entries and of the real and
imaginary parts of the entries above the diagonal. -/
theorem coordVolume_complex : coordVolume ℂ m = hermitianLebesgue m := by
  have h : (2 : ℝ) ^ (-(coneDim ℂ m - m) / 2) * 2 ^ ((m : ℝ) * (m - 1) / 2) = 1 := by
    rw [← Real.rpow_add two_pos, show -(coneDim ℂ m - m) / 2 + (m : ℝ) * (m - 1) / 2 = 0 by
      rw [coneDim_complex]; ring, Real.rpow_zero]
  rw [coordVolume_def, volume_hermitianMatrix_eq_smul_hermitianLebesgue, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), h, ENNReal.ofReal_one, one_smul]

/-- `coordVolume` is an additive Haar measure. -/
instance : (coordVolume 𝕜 m).IsAddHaarMeasure :=
  .smul _ (by positivity) ENNReal.ofReal_ne_top

variable (𝕜 m) in
/-- The invariant measure `d_*X = (det X) ^ (-h) dX` on the cone of positive definite matrices, as a
measure on all self-adjoint matrices. -/
def invMeasure : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  ((coordVolume 𝕜 m).restrict (posCone 𝕜 m)).withDensity
    fun X ↦ ENNReal.ofReal (hdet X ^ (-dimDivRank 𝕜 m))

/-- The defining formula of `invMeasure`. -/
theorem invMeasure_def :
    invMeasure 𝕜 m = ((coordVolume 𝕜 m).restrict (posCone 𝕜 m)).withDensity
      fun X ↦ ENNReal.ofReal (hdet X ^ (-dimDivRank 𝕜 m)) :=
  (rfl)

/-- Lower integrals for the invariant measure. No measurability is needed, since the density is
finite. -/
theorem lintegral_invMeasure (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X, f X ∂invMeasure 𝕜 m =
      ∫⁻ X in posCone 𝕜 m, ENNReal.ofReal (hdet X ^ (-dimDivRank 𝕜 m)) * f X
        ∂coordVolume 𝕜 m := by
  rw [invMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable]
  · rfl
  · exact (continuous_hdet.measurable.pow_const _).ennreal_ofReal
  · exact .of_forall fun _ ↦ ENNReal.ofReal_lt_top

/-- The invariant measure is carried by the cone. -/
theorem ae_mem_posCone_invMeasure : ∀ᵐ X ∂invMeasure 𝕜 m, X ∈ posCone 𝕜 m :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_posCone)

/-- **Invariance under congruence**: `d_*X` is invariant under `X ↦ C * X * Cᴴ` for
invertible `C`. -/
theorem measurePreserving_selfAdjointConjugate_invMeasure {C : Matrix (Fin m) (Fin m) 𝕜}
    (hC : C.det ≠ 0) :
    MeasurePreserving (selfAdjointConjugate ℝ C) (invMeasure 𝕜 m) (invMeasure 𝕜 m) := by
  have hmeas : Measurable (selfAdjointConjugate ℝ C) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  refine ⟨hmeas, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  have hn : 0 < ‖C.det‖ := norm_pos_iff.2 hC
  have hc : 0 < ‖C.det‖ ^ (-(2 * dimDivRank 𝕜 m)) := Real.rpow_pos_of_pos hn _
  rw [lintegral_map hf hmeas, lintegral_invMeasure, lintegral_invMeasure,
    ← lintegral_indicator measurableSet_posCone, ← lintegral_indicator measurableSet_posCone,
    ← ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_congr fun X ↦ ?_).trans (lintegral_comp_selfAdjointConjugate _ hC _)
  by_cases hX : X ∈ posCone 𝕜 m
  · rw [Set.indicator_of_mem hX,
      Set.indicator_of_mem ((selfAdjointConjugate_mem_posCone_iff hC).2 hX), ← mul_assoc,
      ← ENNReal.ofReal_mul hc.le, hdet_selfAdjointConjugate,
      Real.mul_rpow (sq_nonneg _) (hdet_pos hX).le, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    norm_num
  · rw [Set.indicator_of_notMem hX,
      Set.indicator_of_notMem (mt (selfAdjointConjugate_mem_posCone_iff hC).1 hX), mul_zero]

/-- **Invariance under inversion**: `d_*X` is invariant under `X ↦ X⁻¹`. -/
theorem measurePreserving_hermInv_invMeasure :
    MeasurePreserving hermInv (invMeasure 𝕜 m) (invMeasure 𝕜 m) := by
  refine ⟨measurable_hermInv, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf measurable_hermInv, lintegral_invMeasure, lintegral_invMeasure]
  have key := lintegral_posCone_comp_hermInv (coordVolume 𝕜 m)
    fun X ↦ ENNReal.ofReal (hdet X ^ dimDivRank 𝕜 m) * f X
  refine (setLIntegral_congr_fun measurableSet_posCone fun X hX ↦ ?_).trans
    (key.trans (setLIntegral_congr_fun measurableSet_posCone fun X hX ↦ ?_))
  · simp only [hdet_hermInv, Real.inv_rpow (hdet_pos hX).le, Real.rpow_neg (hdet_pos hX).le]
  · have h := hdet_pos hX
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h,
      show -(2 * dimDivRank 𝕜 m) + dimDivRank 𝕜 m = -dimDivRank 𝕜 m by ring]

end TauCeti.SelfAdjointMatrix
