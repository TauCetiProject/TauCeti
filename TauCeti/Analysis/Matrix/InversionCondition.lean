/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Analysis.Calculus.FDeriv.RelativeCondition
public import TauCeti.Analysis.Normed.Ring.StableSequence
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The condition number of matrix inversion

The derivative of inversion at a unit `a` of a complete normed algebra is `E ↦ -a⁻¹ E a⁻¹`. In a
C⋆-ring the operator norm of `E ↦ b E b` is `‖b‖ ^ 2`: the test element `E = star b` gives
`‖b * star b * b‖ = ‖b‖ ^ 3`. With Rice's formula `TauCeti.relativeCondition_eq`, the relative
condition number of inversion at `a` is `‖a⁻¹‖ ^ 2 ‖a‖ / ‖a⁻¹‖ = ‖a‖ ‖a⁻¹‖`, the condition number
`TauCeti.conditionNumber a`. For a real or complex square matrix with the spectral norm this is
`κ₂(A)`.

## Main results

* `CStarRing.norm_self_mul_star_mul_self`: `‖a * star a * a‖ = ‖a‖ ^ 3` in a C⋆-ring.
* `ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_self`: the operator norm of
  `E ↦ a * E * a` is `‖a‖ ^ 2` in a C⋆-ring.
* `TauCeti.relativeCondition_ringInverse`: the relative condition number of `Ring.inverse` at
  `a` in a C⋆-ring that is a normed algebra with summable geometric series is
  `TauCeti.conditionNumber a`.
* `Matrix.relativeCondition_inv`: the relative condition number of `X ↦ X⁻¹` at a real or
  complex square matrix `A`, in the spectral norm, is `κ₂(A) = ‖A‖ ‖A⁻¹‖`.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Theorem 3.1,
  p. 56 (Rice's formula).
-/

public section

open ContinuousLinearMap

section CStarRing

variable {R : Type*} [NonUnitalNormedRing R] [StarRing R] [CStarRing R]

/-- In a C⋆-ring, `‖a * star a * a‖ = ‖a‖ ^ 3`. -/
theorem CStarRing.norm_self_mul_star_mul_self (a : R) : ‖a * star a * a‖ = ‖a‖ ^ 3 := by
  refine le_antisymm ?_ ?_
  · calc ‖a * star a * a‖ ≤ ‖a * star a‖ * ‖a‖ := norm_mul_le _ _
      _ = ‖a‖ ^ 3 := by rw [CStarRing.norm_self_mul_star]; ring
  rcases (norm_nonneg a).eq_or_lt with h | h
  · rw [← h, zero_pow three_ne_zero]
    exact norm_nonneg _
  have hsa : star (a * star a) = a * star a := by rw [star_mul, star_star]
  refine le_of_mul_le_mul_right ?_ h
  calc ‖a‖ ^ 3 * ‖a‖ = ‖a * star a * star (a * star a)‖ := by
        rw [CStarRing.norm_self_mul_star, CStarRing.norm_self_mul_star]; ring
    _ = ‖a * star a * a * star a‖ := by rw [hsa, ← mul_assoc]
    _ ≤ ‖a * star a * a‖ * ‖star a‖ := norm_mul_le _ _
    _ = ‖a * star a * a‖ * ‖a‖ := by rw [norm_star]

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 R R]
  [SMulCommClass 𝕜 R R]

/-- In a C⋆-ring, the operator norm of `E ↦ a * E * a` is `‖a‖ ^ 2`. -/
theorem ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_self (a : R) :
    ‖mulLeftRight 𝕜 R a a‖ = ‖a‖ ^ 2 := by
  refine le_antisymm ((opNorm_mulLeftRight_apply_apply_le 𝕜 R a a).trans_eq (sq _).symm) ?_
  rcases (norm_nonneg a).eq_or_lt with h | h
  · rw [← h, zero_pow two_ne_zero]
    exact norm_nonneg _
  refine le_of_mul_le_mul_right ?_ h
  calc ‖a‖ ^ 2 * ‖a‖ = ‖mulLeftRight 𝕜 R a a (star a)‖ := by
        rw [mulLeftRight_apply, CStarRing.norm_self_mul_star_mul_self, ← pow_succ]
    _ ≤ ‖mulLeftRight 𝕜 R a a‖ * ‖star a‖ := le_opNorm _ _
    _ = ‖mulLeftRight 𝕜 R a a‖ * ‖a‖ := by rw [norm_star]

end CStarRing

namespace TauCeti

/-- The relative condition number of inversion at an element `a` of a C⋆-ring that is a normed
algebra with summable geometric series over a densely normed field `𝕜` is the condition number
`‖a‖ ‖a⁻¹‖`. At a non-unit both sides are `0`. -/
theorem relativeCondition_ringInverse (𝕜 : Type*) {R : Type*} [DenselyNormedField 𝕜]
    [NormedRing R] [StarRing R] [CStarRing R] [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R]
    (a : R) : relativeCondition Ring.inverse a = ENNReal.ofReal (conditionNumber a) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [(relativeCondition_eq (hasFDerivAt_ringInverse (𝕜 := 𝕜) u)).2, norm_neg,
      opNorm_mulLeftRight_apply_apply_self, conditionNumber_def, Ring.inverse_unit]
    congr 1
    rcases (norm_nonneg (↑u⁻¹ : R)).eq_or_lt with h | h
    · rw [← h]
      simp
    · field_simp
  · rw [conditionNumber_of_not_isUnit ha, ENNReal.ofReal_zero]
    exact relativeCondition_eq_zero_of_norm_eq_zero (by rw [Ring.inverse_non_unit a ha, norm_zero])

end TauCeti

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-- The relative condition number of inversion at a real or complex square matrix `A`, in the
spectral norm, is `κ₂(A) = ‖A‖ ‖A⁻¹‖`. At a singular matrix both sides are `0`. -/
theorem relativeCondition_inv {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    TauCeti.relativeCondition (fun X : Matrix n n 𝕜 ↦ X⁻¹) A =
      ENNReal.ofReal (TauCeti.conditionNumber A) := by
  have hinv : (fun X : Matrix n n 𝕜 ↦ X⁻¹) = Ring.inverse :=
    funext fun X ↦ X.nonsing_inv_eq_ringInverse
  rw [hinv]
  exact TauCeti.relativeCondition_ringInverse 𝕜 A

end Matrix
