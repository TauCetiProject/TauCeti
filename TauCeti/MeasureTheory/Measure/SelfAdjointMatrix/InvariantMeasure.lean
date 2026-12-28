/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Inversion
import Mathlib.Data.Nat.Choose.Cast

/-!
# Dimension of the self-adjoint matrices and invariance under inversion

The real dimension of the self-adjoint matrices is `m * dimDivRank 𝕜 m`. On the positive
definite cone, the Jacobian of inversion cancels the change in the determinant density of
`invMeasure`. Together with `map_selfAdjointConjugate_invMeasure` from the coordinate volume
module, this gives invariance under both inversion and invertible congruences.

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
  rw [coneDim_def, dimDivRank_eq_one_add_theta_mul]
  ring

/-- `coneDim 𝕜 m` is the real dimension of the space of self-adjoint `m × m` matrices over `𝕜`. -/
theorem finrank_eq_coneDim :
    (finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ) = coneDim 𝕜 m := by
  have h : (m.choose 2 : ℝ) = m * (m - 1) / 2 := Nat.cast_choose_two ℝ m
  rw [selfAdjointCoordinates.toLinearEquiv.finrank_eq, coneDim_def, theta_def]
  simp only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, card_finStrictUpper, Nat.nsmul_eq_mul, Nat.cast_add,
    Nat.cast_mul, h]
  ring

/-- The coordinate measure scales Frobenius volume by a factor determined by the
off-diagonal dimension. -/
theorem coordVolume_eq_smul_volume [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    coordVolume 𝕜 m = ENNReal.ofReal (2 ^ (-(coneDim 𝕜 m - m) / 2)) • volume := by
  rw [coordVolume_def, coneDim_def, theta_def]
  congr 3
  ring

variable {𝕜 m} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- The invariant measure is carried by the cone. -/
theorem ae_mem_posCone_invMeasure : ∀ᵐ X ∂invMeasure 𝕜 m, X ∈ posCone 𝕜 m := by
  rw [invMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_posCone)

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
