/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Analysis.Normed.Ring.StableSequence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The reciprocal condition number of a continuous linear map

The reciprocal condition number `TauCeti.invCond A = 1 / (‖A‖ ‖A⁻¹‖)` of a continuous linear map
`A : E →L[𝕜] F` between two normed spaces, with the inverse taken as
`ContinuousLinearMap.inverse`. It is `0` when `A` is not invertible, and for an operator on a
single space it is the reciprocal of the ring-level `TauCeti.conditionNumber`.

## Main results

* `TauCeti.invCond_eq_inv_conditionNumber`: `invCond A = (conditionNumber A)⁻¹` for `A : E →L E`.
* `TauCeti.invCond_pos`: an invertible map on a nontrivial space has positive `invCond`.
* `TauCeti.continuousAt_invCond`: on a Banach space, `invCond` is continuous at invertible maps.
-/

public section

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The reciprocal condition number `1 / (‖A‖ ‖A⁻¹‖)` of a continuous linear map, in the operator
norm. It is `0` when `A` is not invertible. For an operator on a single space it is the
reciprocal of `TauCeti.conditionNumber` (`TauCeti.invCond_eq_inv_conditionNumber`); the definition
here also covers maps between two spaces. -/
noncomputable def invCond (A : E →L[𝕜] F) : ℝ :=
  (‖A‖ * ‖A.inverse‖)⁻¹

theorem invCond_def (A : E →L[𝕜] F) : invCond A = (‖A‖ * ‖A.inverse‖)⁻¹ :=
  invCond.eq_def A

theorem invCond_nonneg (A : E →L[𝕜] F) : 0 ≤ invCond A := by
  rw [invCond_def]
  positivity

/-- The reciprocal condition number of a noninvertible map is `0`. -/
theorem invCond_of_not_isInvertible {A : E →L[𝕜] F} (h : ¬ A.IsInvertible) : invCond A = 0 := by
  rw [invCond_def, ContinuousLinearMap.inverse_of_not_isInvertible h, norm_zero, mul_zero,
    inv_zero]

/-- For an operator on one space, `invCond` is the reciprocal of the condition number in the
normed ring of operators. -/
theorem invCond_eq_inv_conditionNumber (A : E →L[𝕜] E) : invCond A = (conditionNumber A)⁻¹ := by
  rw [invCond_def, conditionNumber_def, ContinuousLinearMap.ringInverse_eq_inverse]

/-- The reciprocal condition number of an invertible map on a nontrivial space is positive. -/
theorem invCond_pos [Nontrivial E] {A : E →L[𝕜] F} (hA : A.IsInvertible) : 0 < invCond A := by
  obtain ⟨e, rfl⟩ := hA
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h₁ : (e : E →L[𝕜] F) ≠ 0 := fun h ↦ hx (e.map_eq_zero_iff.1 (by simpa using congr($h x)))
  have h₂ : (e.symm : F →L[𝕜] E) ≠ 0 := fun h ↦ hx (by simpa using congr($h (e x)))
  rw [invCond_def, ContinuousLinearMap.inverse_equiv]
  exact inv_pos.2 (mul_pos (norm_pos_iff.2 h₁) (norm_pos_iff.2 h₂))

/-- The reciprocal condition number is continuous at an invertible map on a Banach space, since
inversion is continuous there. -/
theorem continuousAt_invCond [CompleteSpace E] {A : E →L[𝕜] F} (hA : A.IsInvertible) :
    ContinuousAt invCond A := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine (continuousAt_const (y := (0 : ℝ))).congr (.of_forall fun B ↦ ?_)
    rw [invCond_def, B.opNorm_subsingleton, zero_mul, inv_zero]
  rw [funext invCond_def]
  refine (continuous_norm.continuousAt.mul
    (hA.contDiffAt_map_inverse (n := 0)).continuousAt.norm).inv₀ fun h ↦ ?_
  exact (invCond_pos hA).ne' ((invCond_def A).trans (inv_eq_zero.2 h))

end TauCeti
