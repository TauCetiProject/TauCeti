/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniqueness for damped second-order equations

A solution `w` of a second-order equation `w'' = -c(r) w' + q(r) w` on `(0, ∞)` with damping
`c ≥ 0` and bounded `q` that starts from rest at `0`, `w(0) = w'(0) = 0`, vanishes. The damping
`c` may be singular at `0`, as in the radial equations `w'' + ((n - 1) / r) w' = μ w`, to which the
uniqueness theorem for Lipschitz equations does not apply. The theorem
`TauCeti.eq_zero_of_inner_deriv_le` states this for functions with values in a real inner product
space, and uses only the inequality `⟪w'', w'⟫ ≤ K ‖w‖ ‖w'‖`, which the damping term satisfies.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti

/-- **Uniqueness for damped second-order equations.** Let `w` have derivative `w'` and second
derivative `w''` on `(0, ∞)`, with `w` and `w'` continuous on `[0, ∞)`. If
`⟪w'', w'⟫ ≤ K ‖w‖ ‖w'‖` on `(0, ∞)` and `w 0 = w' 0 = 0`, then `w = 0` on `[0, ∞)`. -/
theorem eq_zero_of_inner_deriv_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w w' w'' : ℝ → V} {K : ℝ} (hw : ContinuousOn w (Ici 0)) (hw' : ContinuousOn w' (Ici 0))
    (hd : ∀ r, 0 < r → HasDerivAt w (w' r) r) (hd' : ∀ r, 0 < r → HasDerivAt w' (w'' r) r)
    (hle : ∀ r, 0 < r → ⟪w'' r, w' r⟫ ≤ K * (‖w r‖ * ‖w' r‖)) (h0 : w 0 = 0) (h0' : w' 0 = 0)
    {r : ℝ} (hr : 0 ≤ r) : w r = 0 := by
  set C := |1 + K|
  -- The energy `‖w‖² + ‖w'‖²` grows at most like `exp (C r)`, and it vanishes at `0`.
  let G (t : ℝ) : ℝ := (‖w t‖ ^ 2 + ‖w' t‖ ^ 2) * Real.exp (-(C * t))
  have hG (t : ℝ) (ht : 0 < t) : HasDerivAt G ((2 * ⟪w t, w' t⟫ + 2 * ⟪w' t, w'' t⟫) *
      Real.exp (-(C * t)) + (‖w t‖ ^ 2 + ‖w' t‖ ^ 2) * (Real.exp (-(C * t)) * -(C * 1))) t :=
    ((hd t ht).norm_sq.add (hd' t ht).norm_sq).mul
      (HasDerivAt.exp ((hasDerivAt_id' t).const_mul C).fun_neg)
  have hanti : AntitoneOn G (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Ici] at ht
      exact (hG t ht).differentiableAt.differentiableWithinAt
    rw [interior_Ici] at ht
    rw [(hG t ht).deriv]
    have h1 := real_inner_le_norm (w t) (w' t)
    have h2 := hle t ht
    rw [real_inner_comm] at h2
    have h3 : 2 * ((1 + K) * (‖w t‖ * ‖w' t‖)) ≤ C * (‖w t‖ ^ 2 + ‖w' t‖ ^ 2) := by
      have h4 : (1 + K) * (‖w t‖ * ‖w' t‖) ≤ C * (‖w t‖ * ‖w' t‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      nlinarith [mul_nonneg (abs_nonneg (1 + K)) (sq_nonneg (‖w t‖ - ‖w' t‖))]
    nlinarith [Real.exp_pos (-(C * t))]
  have h := hanti self_mem_Ici (mem_Ici.2 hr) hr
  simp only [G, h0, h0', norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, zero_mul] at h
  have h5 := nonpos_of_mul_nonpos_left h (Real.exp_pos _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (by linarith [sq_nonneg ‖w' r‖]) (sq_nonneg _)))

end TauCeti
