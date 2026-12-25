/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.RCLike.Basic

import TauCeti.Analysis.Calculus.MeanValue.Quadratic

/-!
# The nonlinear part of a map along a family of points

Let `n : E → F` be a map of normed spaces over a nontrivially normed field `𝕜` and `u : X → E` a
family of points, such as a curve. In the affine chart `x ↦ u s + x` about the point `u s`,

`n(u s + x) = n(u s) + dn(u s) x + N s x`,

and this file defines the nonlinear part `N` (`TauCeti.nonlinearRemainder`). If `n` is
differentiable on the closed balls of radius `r` about the points of `u`, with
`‖dn(z) - dn(u s)‖ ≤ L ‖z - u s‖` there, then `N` is jointly continuous on `X × closedBall 0 r` when
`u` is continuous (`TauCeti.continuousOn_nonlinearRemainder`), and it is quadratic:

`‖N s x - N s y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` for `‖x‖, ‖y‖ ≤ r`

when `𝕜` is `ℝ` or `ℂ` (`TauCeti.norm_nonlinearRemainder_sub_le`), by the quadratic mean value
inequality (`Convex.norm_image_sub_sub_le_of_norm_fderiv_sub_le`). These are the hypotheses
under which `N` acts between function spaces with a quadratic estimate.
-/

public section

noncomputable section

open Metric Set

namespace TauCeti

variable {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : E → F} {u : X → E} {L r : ℝ}

variable (𝕜) in
/-- **The nonlinear part of a map `n` along a family of points `u`**: the family of maps
`N s x = n(u s + x) - n(u s) - dn(u s) x`, so that `n(u s + x) = n(u s) + dn(u s) x + N s x`. -/
def nonlinearRemainder (n : E → F) (u : X → E) (s : X) (x : E) : F :=
  n (u s + x) - n (u s) - fderiv 𝕜 n (u s) x

variable (𝕜) in
/-- The value of the nonlinear part of a map along a family of points. -/
theorem nonlinearRemainder_apply (n : E → F) (u : X → E) (s : X) (x : E) :
    nonlinearRemainder 𝕜 n u s x = n (u s + x) - n (u s) - fderiv 𝕜 n (u s) x :=
  (rfl)

variable (𝕜) in
/-- The nonlinear part of a map along a family of points vanishes at `0`. -/
@[simp]
theorem nonlinearRemainder_zero (n : E → F) (u : X → E) (s : X) :
    nonlinearRemainder 𝕜 n u s 0 = 0 := by
  simp [nonlinearRemainder_apply]

/-- If `n` is differentiable on the closed balls of radius `r` about the points of a continuous
map `u`, with `‖dn(z) - dn(u s)‖ ≤ L ‖z - u s‖` there, its nonlinear part along `u` is jointly
continuous on `X × closedBall 0 r`. -/
theorem continuousOn_nonlinearRemainder [TopologicalSpace X] (hu : Continuous u)
    (hn : ∀ s, ∀ z ∈ closedBall (u s) r, DifferentiableAt 𝕜 n z)
    (hn' : ∀ s, ∀ z ∈ closedBall (u s) r, ‖fderiv 𝕜 n z - fderiv 𝕜 n (u s)‖ ≤ L * ‖z - u s‖) :
    ContinuousOn (Function.uncurry (nonlinearRemainder 𝕜 n u)) (univ ×ˢ closedBall 0 r) := by
  rcases le_or_gt r 0 with hr | hr
  · -- For `r ≤ 0` the ball is at most the origin, where the nonlinear part vanishes.
    refine (continuousOn_const (c := (0 : F))).congr ?_
    rintro ⟨s, x⟩ ⟨-, hx⟩
    obtain rfl : x = 0 := norm_le_zero_iff.1 ((mem_closedBall_zero_iff.1 hx).trans hr)
    simp
  -- The derivative of `n` is continuous along `u`.
  have hfu : Continuous fun s ↦ fderiv 𝕜 n (u s) :=
    continuous_iff_continuousAt.2 fun s ↦ ContinuousAt.comp
      (continuousAt_of_locally_lipschitz hr L fun z hz ↦ by
        simpa only [dist_eq_norm] using hn' s z (mem_closedBall.2 hz.le)) hu.continuousAt
  rintro ⟨s, x⟩ ⟨-, hx⟩
  have hx' : u s + x ∈ closedBall (u s) r := by
    simpa [dist_eq_norm] using hx
  refine ContinuousAt.continuousWithinAt ?_
  have h₁ : ContinuousAt (fun p : X × E ↦ n (u p.1 + p.2)) (s, x) :=
    (hn s _ hx').continuousAt.comp (f := fun p : X × E ↦ u p.1 + p.2) (by fun_prop)
  have h₂ : ContinuousAt (fun p : X × E ↦ n (u p.1)) (s, x) :=
    (hn s _ (mem_closedBall_self hr.le)).continuousAt.comp (f := fun p : X × E ↦ u p.1)
      (by fun_prop)
  exact (h₁.sub h₂).sub ((hfu.comp continuous_fst).clm_apply continuous_snd).continuousAt

/-- **The nonlinear part is quadratic.** Let `𝕜` be `ℝ` or `ℂ`. If `n` is differentiable on the
closed ball of radius `r` about `u s`, with `‖dn(z) - dn(u s)‖ ≤ L ‖z - u s‖` there, then
`‖N s x - N s y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` for `‖x‖, ‖y‖ ≤ r`. -/
theorem norm_nonlinearRemainder_sub_le [IsRCLikeNormedField 𝕜] [NormedSpace ℝ E] {s : X}
    (hn : ∀ z ∈ closedBall (u s) r, DifferentiableAt 𝕜 n z)
    (hn' : ∀ z ∈ closedBall (u s) r, ‖fderiv 𝕜 n z - fderiv 𝕜 n (u s)‖ ≤ L * ‖z - u s‖) {x y : E}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖nonlinearRemainder 𝕜 n u s x - nonlinearRemainder 𝕜 n u s y‖ ≤
      L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hmem {v : E} (hv : ‖v‖ ≤ r) : u s + v ∈ closedBall (u s) r := by
    simpa [dist_eq_norm] using hv
  have key := (convex_closedBall (u s) r).norm_image_sub_sub_le_of_norm_fderiv_sub_le
    hn hn' (hmem hy) (hmem hx)
  simp only [add_sub_cancel_left, add_sub_add_left_eq_sub] at key
  calc ‖nonlinearRemainder 𝕜 n u s x - nonlinearRemainder 𝕜 n u s y‖ =
        ‖n (u s + x) - n (u s + y) - fderiv 𝕜 n (u s) (x - y)‖ := by
        rw [nonlinearRemainder_apply, nonlinearRemainder_apply, map_sub]; congr 1; abel
    _ ≤ L / 2 * (‖y‖ + ‖x‖) * ‖x - y‖ := key
    _ = L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by rw [add_comm ‖y‖]

end TauCeti
