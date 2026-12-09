/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The normwise backward error

Let `X` and `Y` be seminormed spaces over `𝕜 = ℝ` or `ℂ`, let `A : X →L[𝕜] Y`, `y ∈ X`,
`b ∈ Y`, and let `α, β ≥ 0` be tolerances with `α ‖y‖ + β = 0` only when `A y = b`. The least
`ε ≥ 0` for which some `ΔA` and `Δb` with `‖ΔA‖ ≤ ε α` and `‖Δb‖ ≤ ε β` satisfy
`(A + ΔA) y = b + Δb` is `‖b - A y‖ / (α ‖y‖ + β)`, read as `0` when `α ‖y‖ + β = 0`. This is
the formula of Rigal and Gaches. With `α = ‖A‖` and `β = ‖b‖` it is the relative normwise backward
error.

## Main statements

* `ContinuousLinearMap.norm_sub_apply_le_of_add_apply_eq`: if `(A + ΔA) y = b + Δb`, then
  `‖b - A y‖ ≤ ‖ΔA‖ ‖y‖ + ‖Δb‖`.
* `ContinuousLinearMap.isLeast_normwise_backwardError`: the formula of Rigal and Gaches.

## References

Attributed to J. L. Rigal and J. Gaches. Two special cases are classical:

* J. W. Demmel, notes for Math 221, Lecture 3, dated 10 September 2024, the theorem on the
  smallest `E` with `(A + E) x' = b`: the case `β = 0` with the Euclidean norm.
* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  Proposition 3.4 (p. 66): the eigenpair case.
-/

public section

namespace ContinuousLinearMap

/-- If a perturbation `(ΔA, Δb)` makes `y` an exact solution, `(A + ΔA) y = b + Δb`, then the
residual `b - A y` has norm at most `‖ΔA‖ ‖y‖ + ‖Δb‖`. -/
theorem norm_sub_apply_le_of_add_apply_eq {𝕜 𝕜₂ X Y : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜₂] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜₂ Y] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]
    {A ΔA : X →SL[σ] Y} {y : X} {b Δb : Y} (h : (A + ΔA) y = b + Δb) :
    ‖b - A y‖ ≤ ‖ΔA‖ * ‖y‖ + ‖Δb‖ := by
  rw [add_apply] at h
  have hr : b - A y = ΔA y - Δb :=
    sub_eq_sub_iff_add_eq_add.2 (h.symm.trans (add_comm _ _))
  calc ‖b - A y‖ = ‖ΔA y - Δb‖ := by rw [hr]
    _ ≤ ‖ΔA y‖ + ‖Δb‖ := norm_sub_le _ _
    _ ≤ ‖ΔA‖ * ‖y‖ + ‖Δb‖ := by gcongr; exact ΔA.le_opNorm y

/-- The normwise backward error (Rigal and Gaches): the least `ε ≥ 0` for which perturbations
`ΔA` and `Δb` with `‖ΔA‖ ≤ ε α` and `‖Δb‖ ≤ ε β` make `y` an exact solution of
`(A + ΔA) y = b + Δb` is `‖b - A y‖ / (α ‖y‖ + β)`, read as `0` when `α ‖y‖ + β = 0`. -/
theorem isLeast_normwise_backwardError {𝕜 X Y : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (A : X →L[𝕜] Y) (y : X) (b : Y)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hzero : α * ‖y‖ + β = 0 → A y = b) :
    IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : X →L[𝕜] Y) (Δb : Y), ‖ΔA‖ ≤ ε * α ∧ ‖Δb‖ ≤ ε * β ∧
      (A + ΔA) y = b + Δb} (‖b - A y‖ / (α * ‖y‖ + β)) := by
  set D := α * ‖y‖ + β
  have hD0 : 0 ≤ D := by positivity
  refine ⟨⟨div_nonneg (norm_nonneg _) hD0, ?_⟩, ?_⟩
  · rcases hD0.eq_or_lt with h0 | hpos
    · have hr : A y = b := hzero h0.symm
      exact ⟨0, 0, by simp [hr], by simp [hr], by simp [hr]⟩
    -- A rank-one perturbation `z ↦ (α / D) g(z) r` of `A`, with `g y = ‖y‖`, and `-(β / D) r`.
    obtain ⟨g, hg, hgy⟩ := exists_dual_vector'' 𝕜 y
    have hc : ‖y‖ * (α / D) + β / D = 1 := by
      field_simp
      linarith
    have hc' : (‖y‖ : 𝕜) * ((α / D : ℝ) : 𝕜) = 1 - ((β / D : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, ← hc, add_sub_cancel_right]
    refine ⟨g.smulRight (((α / D : ℝ) : 𝕜) • (b - A y)), -(((β / D : ℝ) : 𝕜) • (b - A y)),
      ?_, ?_, ?_⟩
    · rw [norm_smulRight_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg hα hD0)]
      calc ‖g‖ * (α / D * ‖b - A y‖) ≤ 1 * (α / D * ‖b - A y‖) := by gcongr
        _ = ‖b - A y‖ / D * α := by ring
    · rw [norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg hβ hD0)]
      exact le_of_eq (by ring)
    · rw [add_apply, smulRight_apply, hgy, smul_smul, hc', sub_smul, one_smul]
      abel
  · rintro ε ⟨hε, ΔA, Δb, hΔA, hΔb, h⟩
    rcases hD0.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]
      exact hε
    rw [div_le_iff₀ hpos]
    calc ‖b - A y‖ ≤ ‖ΔA‖ * ‖y‖ + ‖Δb‖ := norm_sub_apply_le_of_add_apply_eq h
      _ ≤ ε * α * ‖y‖ + ε * β := by gcongr
      _ = ε * (α * ‖y‖ + β) := by ring

end ContinuousLinearMap
