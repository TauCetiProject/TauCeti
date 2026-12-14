/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Möbius congruence for matrix contractions

Let `T` and `X` be square matrices over `ℝ` or `ℂ` with `T (1 + conj γ X) = γ + X`, so that `T` is
the image of `X` under the Möbius map `x ↦ (γ + x) / (1 + conj γ x)` of the unit disc. For
`‖γ‖ < 1` the factor `U = 1 + conj γ X` is invertible
(`TauCeti.isUnit_one_add_smul_of_mul_eq`), and `U` is a congruence between the identity defects:
`Uᴴ (1 - Tᴴ T) U = (1 - ‖γ‖²) (1 - Xᴴ X)`
(`TauCeti.star_mul_one_sub_conjTranspose_mul_self_mul_of_mul_eq`). So `1 - Tᴴ * T` and
`1 - Xᴴ * X` are positive semidefinite together, and positive definite together: the Möbius map
preserves contractions and strict contractions. This is the matrix step of the Schur algorithm.

## Main results

* `TauCeti.isUnit_one_add_smul_of_mul_eq`: the factor `1 + conj γ X` is invertible.
* `TauCeti.star_mul_one_sub_conjTranspose_mul_self_mul_of_mul_eq`: the congruence identity.
* `TauCeti.posSemidef_one_sub_conjTranspose_mul_self_iff_of_mul_eq`,
  `TauCeti.posDef_one_sub_conjTranspose_mul_self_iff_of_mul_eq`: the identity defects of `T` and
  `X` are positive semidefinite, and positive definite, together.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {T X : Matrix ι ι 𝕜} {γ : 𝕜}

/-- If `T (1 + conj γ X) = γ + X` with `‖γ‖ < 1`, then the factor `1 + conj γ X` is invertible. -/
theorem isUnit_one_add_smul_of_mul_eq (hγ : ‖γ‖ < 1)
    (h : T * (1 + starRingEnd 𝕜 γ • X) = γ • 1 + X) : IsUnit (1 + starRingEnd 𝕜 γ • X) := by
  have hr : 1 - starRingEnd 𝕜 γ * γ ≠ 0 := by
    rw [RCLike.conj_mul, sub_ne_zero, ne_comm, ← RCLike.ofReal_pow, ne_eq, ← RCLike.ofReal_one,
      RCLike.ofReal_inj]
    nlinarith [norm_nonneg γ]
  -- `U v = 0` forces `(γ + X) v = T U v = 0`, and together these give `(1 - ‖γ‖²) v = 0`.
  refine mulVec_injective_iff_isUnit.mp fun v w hvw ↦ sub_eq_zero.mp ?_
  have hu : (1 + starRingEnd 𝕜 γ • X) *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hγu : (γ • 1 + X) *ᵥ (v - w) = 0 := by rw [← h, ← mulVec_mulVec, hu, mulVec_zero]
  simp only [add_mulVec, one_mulVec, smul_mulVec] at hu hγu
  have : (1 - starRingEnd 𝕜 γ * γ) • (v - w) = 0 := by
    linear_combination (norm := module) hu - starRingEnd 𝕜 γ • hγu
  exact (smul_eq_zero.mp this).resolve_left hr

/-- **Möbius congruence for matrix contractions.** If `T (1 + conj γ X) = γ + X`, then the factor
`U = 1 + conj γ X` satisfies `Uᴴ (1 - Tᴴ T) U = (1 - ‖γ‖²) (1 - Xᴴ X)`. -/
theorem star_mul_one_sub_conjTranspose_mul_self_mul_of_mul_eq
    (h : T * (1 + starRingEnd 𝕜 γ • X) = γ • 1 + X) :
    star (1 + starRingEnd 𝕜 γ • X) * (1 - Tᴴ * T) * (1 + starRingEnd 𝕜 γ • X) =
      ((1 - ‖γ‖ ^ 2 : ℝ) : 𝕜) • (1 - Xᴴ * X) := by
  set U := 1 + starRingEnd 𝕜 γ • X
  have hγ' : ((1 - ‖γ‖ ^ 2 : ℝ) : 𝕜) = 1 - starRingEnd 𝕜 γ * γ := by
    rw [RCLike.conj_mul]
    push_cast
    ring
  have hTU : star U * (1 - Tᴴ * T) * U = star U * U - star (T * U) * (T * U) := by
    rw [star_mul, star_eq_conjTranspose T, mul_sub, sub_mul, mul_one, mul_assoc, mul_assoc,
      mul_assoc]
  rw [hTU, h]
  simp only [U, star_add, star_one, star_smul, star_eq_conjTranspose, RCLike.star_def,
    RCLike.conj_conj, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  rw [hγ']
  module

/-- If `T (1 + conj γ X) = γ + X` with `‖γ‖ < 1`, then `1 - Tᴴ * T` is positive semidefinite
exactly when `1 - Xᴴ * X` is. -/
theorem posSemidef_one_sub_conjTranspose_mul_self_iff_of_mul_eq (hγ : ‖γ‖ < 1)
    (h : T * (1 + starRingEnd 𝕜 γ • X) = γ • 1 + X) :
    (1 - Tᴴ * T).PosSemidef ↔ (1 - Xᴴ * X).PosSemidef := by
  have hr : (0 : ℝ) < 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  rw [← (isUnit_one_add_smul_of_mul_eq hγ h).posSemidef_star_left_conjugate_iff,
    star_mul_one_sub_conjTranspose_mul_self_mul_of_mul_eq h]
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp.smul (RCLike.ofReal_nonneg (K := 𝕜).mpr hr.le)⟩
  have := hp.smul (RCLike.ofReal_nonneg (K := 𝕜).mpr (inv_nonneg.mpr hr.le))
  rwa [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hr.ne', RCLike.ofReal_one,
    one_smul] at this

/-- If `T (1 + conj γ X) = γ + X` with `‖γ‖ < 1`, then `1 - Tᴴ * T` is positive definite exactly
when `1 - Xᴴ * X` is. -/
theorem posDef_one_sub_conjTranspose_mul_self_iff_of_mul_eq (hγ : ‖γ‖ < 1)
    (h : T * (1 + starRingEnd 𝕜 γ • X) = γ • 1 + X) :
    (1 - Tᴴ * T).PosDef ↔ (1 - Xᴴ * X).PosDef := by
  have hr : (0 : ℝ) < 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  rw [← (isUnit_one_add_smul_of_mul_eq hγ h).posDef_star_left_conjugate_iff,
    star_mul_one_sub_conjTranspose_mul_self_mul_of_mul_eq h]
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp.smul (RCLike.ofReal_pos (K := 𝕜).mpr hr)⟩
  have := hp.smul (RCLike.ofReal_pos (K := 𝕜).mpr (inv_pos.mpr hr))
  rwa [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hr.ne', RCLike.ofReal_one,
    one_smul] at this

end TauCeti
