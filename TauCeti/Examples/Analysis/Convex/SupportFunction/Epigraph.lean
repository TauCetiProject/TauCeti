/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SupportFunction.Epigraph
import Mathlib.Analysis.Convex.Mul

/-!
# Checks: the closed perspective of the squared norm

On a real Hilbert space, the closed perspective of `x ↦ ‖x‖ ^ 2` is `‖x‖ ^ 2 / t` for `t > 0`. At
`t = 0` it is `0` at `x = 0` and `⊤` at every `x ≠ 0`, and it is `⊤` for `t < 0`
(`closedPerspective_sq_norm`). In particular its value at `(x, 0)` with `x ≠ 0` is not `0`, the
value that the convention `0 * ‖x / 0‖ ^ 2 = 0` would give.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.Examples.SupportFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The support function of the whole space is `⊤` away from `0`. -/
theorem supportFunction_innerₗ_univ_of_ne_zero {x : H} (hx : x ≠ 0) :
    supportFunction (innerₗ H) univ x = ⊤ := by
  by_contra h
  obtain ⟨M, hM⟩ := (supportFunction_ne_top_iff (innerₗ H)).1 h
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have hle := hM (mem_image_of_mem _ (mem_univ (((M + 1) / ‖x‖ ^ 2) • x)))
  rw [innerₗ_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hpos.ne'] at hle
  linarith

/-- The conjugate of the squared norm is finite everywhere. -/
theorem fenchelConjugate_sq_norm_ne_top (y : H) :
    fenchelConjugate (innerₗ H) (fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) y ≠ ⊤ :=
  fenchelConjugate_coe_ne_top_of_quadratic_minorant two_pos 0 0 (fun p ↦ by simp) y

open scoped Classical in
/-- The closed perspective of the squared norm: `‖x‖ ^ 2 / t` for `t > 0`, `0` at the origin, and
`⊤` elsewhere. -/
theorem closedPerspective_sq_norm [CompleteSpace H] (x : H) (t : ℝ) :
    supportFunction (epigraphPairing (innerₗ H))
        {q : H × ℝ | fenchelConjugate (innerₗ H) (fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) q.1 ≤ q.2}
        (x, t) =
      if 0 < t then ((‖x‖ ^ 2 / t : ℝ) : EReal) else if t = 0 ∧ x = 0 then 0 else ⊤ := by
  have hf : ClosedProperConvex fun x : H ↦ ((‖x‖ ^ 2 : ℝ) : EReal) :=
    (ConvexOn.pow convexOn_univ_norm (fun _ _ ↦ norm_nonneg _) 2).closedProperConvex_coe
      (by fun_prop : Continuous fun x : H ↦ ‖x‖ ^ 2).lowerSemicontinuous
  have h := supportFunction_epigraph_fenchelConjugate_eq_ite exists_innerₗ_eq hf.convex_epigraph
    hf.lowerSemicontinuous hf.ne_bot x t
  rw [flip_innerₗ] at h
  rw [h]
  split_ifs with ht h0 h1 h1
  · rw [← EReal.coe_mul, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    congr 1
    field_simp
  · rw [h1.2, supportFunction_zero _ ⟨0, fenchelConjugate_sq_norm_ne_top 0⟩]
  · simp only [fenchelConjugate_sq_norm_ne_top, not_false_eq_true, ne_eq, ofPred_true]
    exact supportFunction_innerₗ_univ_of_ne_zero fun hx ↦ h1 ⟨h0, hx⟩
  · exact absurd h1.1 h0
  · rfl

end TauCeti.Examples.SupportFunction
