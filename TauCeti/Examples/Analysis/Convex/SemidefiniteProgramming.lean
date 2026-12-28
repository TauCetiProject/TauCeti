/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Checks: a semidefinite program with a duality gap

Minimize `2 y` over the positive semidefinite matrices `!![x, y; y, z]` with `x = 0`. This is the
semidefinite program of `TauCeti.Analysis.Convex.SemidefiniteProgramming` with
`C = !![0, 1; 1, 0]`, a single constraint matrix `!![1, 0; 0, 0]`, and `b = 0`.

* A positive semidefinite matrix with `x = 0` has `y = 0`, so the primal value is `0`
  (`iInf_eq_zero`).
* The slack matrix `!![-t, 1; 1, 0]` is positive semidefinite for no `t`, so the dual program is
  infeasible and has the value `⊥` (`iSup_eq_bot`).

So a feasible program with finite value can have an infeasible dual. The strong duality theorem
`Matrix.semidefiniteProgramming_duality_of_posDef` does not apply, because no positive definite
matrix has `x = 0` (`not_exists_posDef`): its hypothesis of a positive definite feasible point
cannot be weakened to the existence of a positive semidefinite one.
-/

public section

open Matrix

namespace TauCeti.Examples.SemidefiniteProgramming

/-- The objective matrix, with `tr (C * !![x, y; y, z]) = 2 y`. -/
abbrev C : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The family with the single constraint matrix `A () = !![1, 0; 0, 0]`, for which
`tr (A () * !![x, y; y, z]) = x`. -/
abbrev A (_ : Unit) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- The right-hand side of the constraint. -/
abbrev b (_ : Unit) : ℝ := 0

/-- The objective is the sum of the off-diagonal entries. -/
theorem trace_C_mul (X : Matrix (Fin 2) (Fin 2) ℝ) : (C * X).trace = X 1 0 + X 0 1 := by
  simp [trace_fin_two, vecMul, dotProduct]

/-- The constraint says that the upper left entry is zero. -/
theorem forall_re_trace_mul_eq_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ k, RCLike.re (A k * X).trace = b k) ↔ X 0 0 = 0 := by
  simp [b, trace_fin_two, vecMul, dotProduct]

/-- No positive definite matrix is feasible for the primal program. -/
theorem not_exists_posDef :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.PosDef ∧ ∀ k, RCLike.re (A k * X).trace = b k := by
  rintro ⟨X, hX, h⟩
  exact hX.diag_pos.ne' ((forall_re_trace_mul_eq_iff X).1 h)

/-- The value of the primal program is `0`. -/
theorem iInf_eq_zero :
    (⨅ X ∈ {X : Matrix (Fin 2) (Fin 2) ℝ |
        X.PosSemidef ∧ ∀ k, RCLike.re (A k * X).trace = b k},
      (RCLike.re (C * X).trace : EReal)) = 0 := by
  refine le_antisymm (iInf₂_le_of_le 0 ⟨.zero, by simp⟩ (by simp)) (le_iInf₂ fun X ⟨hX, h⟩ ↦ ?_)
  rw [forall_re_trace_mul_eq_iff] at h
  rw [RCLike.re_to_real, trace_C_mul, hX.eq_zero_of_apply_self_eq_zero_left h,
    hX.eq_zero_of_apply_self_eq_zero_right h, add_zero, EReal.coe_zero]

/-- The dual program is infeasible. -/
theorem not_posSemidef_slack (y : Unit → ℝ) : ¬ (C - ∑ k, y k • A k).PosSemidef := fun h ↦ by
  -- The lower right entry of the slack matrix is `0`, and its off-diagonal entries are `1`.
  have h₁₁ : (C - ∑ k, y k • A k) 1 1 = 0 := by simp
  have h₁₀ : (C - ∑ k, y k • A k) 1 0 = 1 := by simp
  exact one_ne_zero (h₁₀.symm.trans (h.eq_zero_of_apply_self_eq_zero_left h₁₁))

/-- The value of the dual program is `⊥`. -/
theorem iSup_eq_bot :
    (⨆ y ∈ {y : Unit → ℝ | (C - ∑ k, y k • A k).PosSemidef}, ((b ⬝ᵥ y : ℝ) : EReal)) = ⊥ :=
  iSup₂_eq_bot.2 fun y hy ↦ (not_posSemidef_slack y hy).elim

end TauCeti.Examples.SemidefiniteProgramming
