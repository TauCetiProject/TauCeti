/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Cauchy's estimate in a right half-plane

If `2 max R 0 < Re z`, the disc of radius `Re z / 2` around `z` lies in the half-plane `R < Re w`,
and on it `Re w` is comparable to `Re z`. Cauchy's estimate on these discs turns a power bound
`‖f w‖ ≤ M (Re w) ^ ν` for a holomorphic function on the half-plane into a bound for the derivative
with the next lower power. For `ν ≤ 1` the derivative bound is nonincreasing in `Re z`, so it gives
a Lipschitz bound on the smaller closed half-planes `t ≤ Re z`.

The analogous estimate in a sector is in `TauCeti.Analysis.Complex.Sector.Deriv`.

## Main results

* `TauCeti.norm_deriv_le_of_halfPlane_bound`: the derivative bound
  `‖f' z‖ ≤ 2 ^ (|ν| + 1) M (Re z) ^ (ν - 1)` for `2 max R 0 < Re z`.
* `TauCeti.norm_sub_le_of_halfPlane_bound`: for `ν ≤ 1`, the Lipschitz bound with constant
  `2 ^ (|ν| + 1) M t ^ (ν - 1)` on `t ≤ Re z`, if `2 max R 0 < t`.
-/

public section

open Complex Metric Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {R M ν : ℝ}

/-- **Cauchy's estimate in a right half-plane.** If `f` is holomorphic on `R < Re w` and bounded
there by `M (Re w) ^ ν`, then `‖f' z‖ ≤ 2 ^ (|ν| + 1) M (Re z) ^ (ν - 1)` for
`2 max R 0 < Re z`. -/
theorem norm_deriv_le_of_halfPlane_bound (hf : DifferentiableOn ℂ f {w | R < w.re})
    (hM : ∀ w : ℂ, R < w.re → ‖f w‖ ≤ M * w.re ^ ν) {z : ℂ} (hz : 2 * max R 0 < z.re) :
    ‖deriv f z‖ ≤ 2 ^ (|ν| + 1) * M * z.re ^ (ν - 1) := by
  have hR := le_max_left R 0
  have h0 := le_max_right R 0
  have hz0 : 0 < z.re := by linarith
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM z (by linarith)))
    (Real.rpow_pos_of_pos hz0 ν)
  have hball {w : ℂ} (hw : w ∈ closedBall z (z.re / 2)) :
      z.re / 2 ≤ w.re ∧ w.re ≤ 2 * z.re := by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h := abs_le.1 ((abs_re_le_norm (w - z)).trans hw)
    rw [sub_re] at h
    constructor <;> linarith
  have hsub : closedBall z (z.re / 2) ⊆ {w | R < w.re} := fun w hw =>
    mem_ofPred.2 (by linarith [(hball hw).1])
  refine (norm_deriv_le_of_forall_mem_closedBall_norm_le hf (half_pos hz0) hsub
    (M := M * (2 ^ |ν| * z.re ^ ν)) fun w hw => (hM w (hsub hw)).trans ?_).trans_eq ?_
  · gcongr
    exact rpow_le_two_rpow_abs_mul (hball hw).1 (hball hw).2
  · rw [Real.rpow_sub_one hz0.ne', Real.rpow_add_one two_ne_zero]
    field_simp

/-- If `f` is holomorphic on `R < Re w` and bounded there by `M (Re w) ^ ν` with `ν ≤ 1`, then `f`
is Lipschitz with constant `2 ^ (|ν| + 1) M t ^ (ν - 1)` on the half-plane `t ≤ Re w`, for
`2 max R 0 < t`. -/
theorem norm_sub_le_of_halfPlane_bound (hν : ν ≤ 1) (hf : DifferentiableOn ℂ f {w | R < w.re})
    (hM : ∀ w : ℂ, R < w.re → ‖f w‖ ≤ M * w.re ^ ν) {t : ℝ} (ht : 2 * max R 0 < t) {u v : ℂ}
    (hu : t ≤ u.re) (hv : t ≤ v.re) :
    ‖f u - f v‖ ≤ 2 ^ (|ν| + 1) * M * t ^ (ν - 1) * ‖u - v‖ := by
  have hR := le_max_left R 0
  have h0 := le_max_right R 0
  have ht0 : 0 < t := by linarith
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM u (by linarith)))
    (Real.rpow_pos_of_pos (ht0.trans_le hu) ν)
  refine (convex_halfSpace_re_ge t).norm_image_sub_le_of_norm_deriv_le
    (fun w (hw : t ≤ w.re) => hf.differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds (mem_ofPred.2 (by linarith))))
    (fun w (hw : t ≤ w.re) => ?_) hv hu
  refine (norm_deriv_le_of_halfPlane_bound hf hM (ht.trans_le hw)).trans ?_
  gcongr ?_ * ?_
  exact Real.rpow_le_rpow_of_nonpos ht0 hw (by linarith)

end TauCeti
