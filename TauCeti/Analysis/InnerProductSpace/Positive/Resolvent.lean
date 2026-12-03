/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Normalized resolvents of positive self-adjoint operators on sectors

Let `P` be a self-adjoint operator on a complex Hilbert space `V`, bounded below by `w ≥ 0`:
`w ‖v‖² ≤ re ⟪P v, v⟫` for every `v`. Its spectrum lies in `[w, ∞)`, so for a reciprocal
spectral parameter `r = 1 / λ` in a sector `Re r ≤ c ‖r‖` with `c < 1`, which avoids the positive
real axis, the operator `1 - r P = -r (P - λ)` is invertible. This file proves this with the
quantitative bound

`(1 - max c (-1)) / 2 * (1 + ‖r‖ w) * ‖(1 - r P)⁻¹‖ ≤ 1`,

uniform in `r` on the sector and in `P` with the given lower bound `w`. It is the operator form of
the scalar inequality `(1 - max c (-1)) / 2 * (1 + ‖r‖ t) ≤ ‖1 - r t‖` for real `t ≥ 0`
(`Complex.mul_one_add_le_norm_one_sub_mul`): for a unit vector `v`, the number
`⟪v, (1 - r P) v⟫ = 1 - r ⟪v, P v⟫` is of that form with `t = ⟪v, P v⟫ ≥ w`. This is the estimate
that makes Hermitian positive matrix-valued symbols parameter-elliptic
(`TauCeti.Symbol.isParameterElliptic_of_isSelfAdjoint`).

## Main results

* `IsSelfAdjoint.mul_norm_le_norm_one_sub_smul_apply`: the lower bound
  `(1 - max c (-1)) / 2 * (1 + ‖r‖ w) ‖v‖ ≤ ‖(1 - r P) v‖`.
* `IsSelfAdjoint.isInvertible_one_sub_smul`: `1 - r P` is invertible for `c < 1`.
* `IsSelfAdjoint.mul_norm_inverse_one_sub_smul_le`: the bound on the norm of its inverse.
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace IsSelfAdjoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {P : V →L[ℂ] V} {w c : ℝ} {r : ℂ}

/-- **The normalized resolvent of a positive self-adjoint operator is bounded below on sectors.**
If `P` is self-adjoint with `w ‖v‖² ≤ re ⟪P v, v⟫` for some `w ≥ 0`, and `r` lies in the sector
`Re r ≤ c ‖r‖`, then `(1 - max c (-1)) / 2 * (1 + ‖r‖ w) ‖v‖ ≤ ‖(1 - r P) v‖` for every `v`. -/
theorem mul_norm_le_norm_one_sub_smul_apply (hP : IsSelfAdjoint P) (hw : 0 ≤ w)
    (hPw : ∀ v, w * ‖v‖ ^ 2 ≤ RCLike.re ⟪P v, v⟫_ℂ) (hr : r.re ≤ c * ‖r‖) (v : V) :
    (1 - max c (-1)) / 2 * (1 + ‖r‖ * w) * ‖v‖ ≤ ‖(1 - r • P) v‖ := by
  set κ := (1 - max c (-1)) / 2
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases le_or_gt κ 0 with hκ | hκ
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hκ (by positivity))
      (norm_nonneg v)).trans (norm_nonneg _)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- The quadratic form `b = ⟪v, P v⟫` is real and at least `w ‖v‖²`.
  set b : ℝ := RCLike.re ⟪P v, v⟫_ℂ
  have hb : ⟪v, P v⟫_ℂ = (b : ℂ) := by
    have hsymm : ⟪P v, v⟫_ℂ = ⟪v, P v⟫_ℂ := by simpa using hP.isSymmetric v v
    have hre := hP.isSymmetric.coe_re_inner_apply_self v
    simp only [ContinuousLinearMap.coe_coe] at hre
    rw [← hsymm, ← hre, RCLike.ofReal_eq_complex_ofReal]
  have hwb : w * ‖v‖ ^ 2 ≤ b := hPw v
  have hb0 : 0 ≤ b / ‖v‖ ^ 2 := div_nonneg (le_trans (by positivity) hwb) (by positivity)
  have hinner : ⟪v, (1 - r • P) v⟫_ℂ = (‖v‖ ^ 2 : ℝ) * (1 - r * ((b / ‖v‖ ^ 2 : ℝ) : ℂ)) := by
    have : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (‖v‖ ^ 2 : ℝ) ≠ 0)
    simp only [sub_apply, one_apply_eq_self, smul_apply, inner_sub_right, inner_smul_right, hb,
      inner_self_eq_norm_sq_to_K]
    push_cast
    field_simp
    simp
  -- Apply the scalar sector bound to `t = b / ‖v‖²`.
  have hsector := Complex.mul_one_add_le_norm_one_sub_mul hr hb0
  have hnorm : ‖⟪v, (1 - r • P) v⟫_ℂ‖ = ‖v‖ ^ 2 * ‖1 - r * ((b / ‖v‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hmain : κ * (1 + ‖r‖ * w) * ‖v‖ ^ 2 ≤ ‖v‖ * ‖(1 - r • P) v‖ :=
    calc κ * (1 + ‖r‖ * w) * ‖v‖ ^ 2 = κ * (‖v‖ ^ 2 + ‖r‖ * (w * ‖v‖ ^ 2)) := by ring
      _ ≤ κ * (‖v‖ ^ 2 + ‖r‖ * b) := by gcongr
      _ = ‖v‖ ^ 2 * (κ * (1 + ‖r‖ * (b / ‖v‖ ^ 2))) := by field_simp
      _ ≤ ‖v‖ ^ 2 * ‖1 - r * ((b / ‖v‖ ^ 2 : ℝ) : ℂ)‖ := by gcongr
      _ = ‖⟪v, (1 - r • P) v⟫_ℂ‖ := hnorm.symm
      _ ≤ ‖v‖ * ‖(1 - r • P) v‖ := norm_inner_le_norm _ _
  nlinarith

/-- **Positive self-adjoint operators have invertible normalized resolvents on sectors.** If `P` is
self-adjoint with `w ‖v‖² ≤ re ⟪P v, v⟫` for some `w ≥ 0`, then `1 - r P` is invertible for every
`r` in a sector `Re r ≤ c ‖r‖` with `c < 1`. -/
theorem isInvertible_one_sub_smul (hP : IsSelfAdjoint P) (hw : 0 ≤ w)
    (hPw : ∀ v, w * ‖v‖ ^ 2 ≤ RCLike.re ⟪P v, v⟫_ℂ) (hc : c < 1) (hr : r.re ≤ c * ‖r‖) :
    (1 - r • P).IsInvertible := by
  have hκ : 0 < (1 - max c (-1)) / 2 * (1 + ‖r‖ * w) :=
    mul_pos (by linarith [max_lt hc (show (-1 : ℝ) < 1 by norm_num)]) (by positivity)
  -- Both `1 - r P` and its adjoint `1 - conj r P` are bounded below, since the sector is invariant
  -- under conjugation.
  have hbelow : ∀ s : ℂ, s.re ≤ c * ‖s‖ → ‖s‖ = ‖r‖ → ∀ v,
      ‖v‖ ≤ ((1 - max c (-1)) / 2 * (1 + ‖r‖ * w))⁻¹ * ‖(1 - s • P) v‖ := fun s hs hsr v ↦ by
    rw [le_inv_mul_iff₀ hκ, ← hsr]
    exact hP.mul_norm_le_norm_one_sub_smul_apply hw hPw hs v
  have hadj : ContinuousLinearMap.adjoint (1 - r • P) = 1 - conj r • P := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one, star_smul, hP.star_eq,
      Complex.star_def]
  have hinj : Function.Injective (ContinuousLinearMap.adjoint (1 - r • P)) := by
    rw [hadj]
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ norm_le_zero_iff.1 ?_
    simpa [hv] using hbelow (conj r) (by simpa using hr) (by simp) v
  exact ContinuousLinearMap.isInvertible_iff_isUnit.2
    (ContinuousLinearMap.isUnit_and_norm_ringInverse_le_of_forall_norm_le (inv_nonneg.2 hκ.le)
      (hbelow r hr rfl) hinj).1

/-- **The normalized resolvent bound of a positive self-adjoint operator on sectors.** If `P` is
self-adjoint with `w ‖v‖² ≤ re ⟪P v, v⟫` for some `w ≥ 0`, and `r` lies in the sector
`Re r ≤ c ‖r‖`, then `(1 - max c (-1)) / 2 * (1 + ‖r‖ w) * ‖(1 - r P)⁻¹‖ ≤ 1`. -/
theorem mul_norm_inverse_one_sub_smul_le (hP : IsSelfAdjoint P) (hw : 0 ≤ w)
    (hPw : ∀ v, w * ‖v‖ ^ 2 ≤ RCLike.re ⟪P v, v⟫_ℂ) (hr : r.re ≤ c * ‖r‖) :
    (1 - max c (-1)) / 2 * (1 + ‖r‖ * w) * ‖(1 - r • P).inverse‖ ≤ 1 := by
  set κ := (1 - max c (-1)) / 2 * (1 + ‖r‖ * w)
  rcases le_or_gt κ 0 with hκ | hκ
  · exact (mul_nonpos_of_nonpos_of_nonneg hκ (norm_nonneg _)).trans zero_le_one
  have h := ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le (inv_nonneg.2 hκ.le)
    fun v ↦ by
      rw [le_inv_mul_iff₀ hκ]
      exact hP.mul_norm_le_norm_one_sub_smul_apply hw hPw hr v
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at h
  calc κ * ‖(1 - r • P).inverse‖ ≤ κ * κ⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hκ.ne'

end IsSelfAdjoint
