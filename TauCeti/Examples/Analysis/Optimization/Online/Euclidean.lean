/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Optimization.Online.Euclidean

/-!
# Follow the regularized leader and mirror descent on a square

On the square `[-1, 1] ^ 2` of `EuclideanSpace ℝ (Fin 2)`, with the Euclidean regularizer
`‖·‖ ^ 2 / 2`, the step `η = 1` and the linear losses `⟪v 0, ·⟫ = ⟪(2, 1/2), ·⟫` and
`⟪v 1, ·⟫ = ⟪(-1, 0), ·⟫`:

* follow the regularized leader plays the clippings of `-(v 0)` and `-(v 0 + v 1)`, so
  `x 1 = (-1, -1/2)` and `x 2 = (-1, -1/2)`;
* mirror descent from `x 0 = 0` takes projected gradient steps, so `x 1 = (-1, -1/2)` and
  `x 2` is the clipping of `x 1 - v 1 = (0, -1/2)`.

The two methods agree after one round and differ after two: follow the regularized leader
projects the accumulated gradient steps, which still leave the square in the first coordinate,
while mirror descent projects after every step and so starts the second step from the boundary.
-/

open TauCeti TauCeti.OnlineConvexOptimization Set Finset

/-- Follow the regularized leader on `[-1, 1] ^ 2` plays the coordinatewise clippings of the
negative cumulative losses. -/
example {v x : ℕ → EuclideanSpace ℝ (Fin 2)} (h0 : v 0 = !₂[2, 1 / 2]) (h1 : v 1 = !₂[-1, 0])
    (hx : IsFTRL (WithLp.ofLp ⁻¹' Icc (-1) 1) (fun y ↦ ‖y‖ ^ 2 / 2) 1
      (fun t ↦ innerSL ℝ (v t)) x) :
    x 1 = !₂[-1, -1 / 2] ∧ x 2 = !₂[-1, -1 / 2] := by
  rw [isFTRL_norm_sq_div_two_preimage_ofLp_Icc_iff (fun _ ↦ by norm_num)] at hx
  refine ⟨PiLp.ext fun i ↦ ?_, PiLp.ext fun i ↦ ?_⟩ <;> fin_cases i <;>
    norm_num [hx, sum_range_succ, h0, h1]

/-- Mirror descent on `[-1, 1] ^ 2` from the origin projects after every step. -/
example {v x : ℕ → EuclideanSpace ℝ (Fin 2)} (h0 : v 0 = !₂[2, 1 / 2]) (h1 : v 1 = !₂[-1, 0])
    (hx : IsMirrorDescent (WithLp.ofLp ⁻¹' Icc (-1) 1) (fun y ↦ ‖y‖ ^ 2 / 2) 1
      (fun t ↦ innerSL ℝ (v t)) x) (hx0 : x 0 = 0) :
    x 1 = !₂[-1, -1 / 2] ∧ x 2 = !₂[0, -1 / 2] := by
  have hab : (-1 : Fin 2 → ℝ) ≤ 1 := fun _ ↦ by norm_num
  have hK : Convex ℝ (WithLp.ofLp ⁻¹' Icc (-1) 1 : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_Icc _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap
  rw [isMirrorDescent_norm_sq_div_two_iff
    (isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)).isComplete hK, hx0] at hx
  have hx1 : x 1 = !₂[-1, -1 / 2] := by
    rw [hx.2, ogd_succ, ogd_zero, metricProj_preimage_ofLp_Icc hab]
    ext i
    fin_cases i <;> norm_num [h0]
  refine ⟨hx1, ?_⟩
  rw [hx.2, ogd_succ, ← hx.2, hx1, metricProj_preimage_ofLp_Icc hab]
  ext i
  fin_cases i <;> norm_num [h1]
