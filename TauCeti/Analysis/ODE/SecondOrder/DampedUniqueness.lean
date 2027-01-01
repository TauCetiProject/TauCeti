/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Uniqueness for damped second-order equations

A solution `w` of a second-order equation `w'' = -c(r) w' + q(r) w` on `(0, r)` with damping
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
derivative `w''` on `(0, r)`, with `w` and `w'` continuous on `[0, r]`. If
`⟪w'', w'⟫ ≤ K ‖w‖ ‖w'‖` on `(0, r)` and `w 0 = w' 0 = 0`, then `w r = 0`. -/
theorem eq_zero_of_inner_deriv_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w w' w'' : ℝ → V} {K r : ℝ} (hw : ContinuousOn w (Icc 0 r)) (hw' : ContinuousOn w' (Icc 0 r))
    (hd : ∀ t ∈ Ioo 0 r, HasDerivAt w (w' t) t) (hd' : ∀ t ∈ Ioo 0 r, HasDerivAt w' (w'' t) t)
    (hle : ∀ t ∈ Ioo 0 r, ⟪w'' t, w' t⟫ ≤ K * (‖w t‖ * ‖w' t‖)) (h0 : w 0 = 0) (h0' : w' 0 = 0)
    (hr : 0 ≤ r) : w r = 0 := by
  set C := |1 + K|
  let E (t : ℝ) := ‖w t‖ ^ 2 + ‖w' t‖ ^ 2
  have hdE (t : ℝ) (ht : t ∈ Ioo 0 r) :
      HasDerivAt E (2 * ⟪w t, w' t⟫ + 2 * ⟪w' t, w'' t⟫) t :=
    (hd t ht).norm_sq.add (hd' t ht).norm_sq
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 r) : deriv E t ≤ C * E t := by
    rw [(hdE t ht).deriv]
    have h1 := real_inner_le_norm (w t) (w' t)
    have h2 := hle t ht
    rw [real_inner_comm] at h2
    have h3 : 2 * ((1 + K) * (‖w t‖ * ‖w' t‖)) ≤ C * (‖w t‖ ^ 2 + ‖w' t‖ ^ 2) := by
      have h4 : (1 + K) * (‖w t‖ * ‖w' t‖) ≤ C * (‖w t‖ * ‖w' t‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      nlinarith [mul_nonneg (abs_nonneg (1 + K)) (sq_nonneg (‖w t‖ - ‖w' t‖))]
    unfold E
    linarith
  have h := eq_zero_on_interval_of_deriv_le_mul (E := E) (by unfold E; fun_prop)
    (fun t ht ↦ (hdE t ht).differentiableAt) (by simp [E, h0, h0'])
    (fun t _ ↦ by unfold E; positivity) hbound (show r ∈ Icc 0 r from ⟨hr, le_rfl⟩)
  change ‖w r‖ ^ 2 + ‖w' r‖ ^ 2 = 0 at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (by linarith [sq_nonneg ‖w' r‖]) (sq_nonneg _)))

end TauCeti
