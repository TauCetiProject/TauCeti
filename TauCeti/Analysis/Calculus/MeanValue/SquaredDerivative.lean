/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Increments bounded by the squared derivative and a quadratic penalty

By Young's inequality, `‖Df(z)‖ r ≤ ‖Df(z)‖² / (4 c) + c r²`. So the increment of a differentiable
map from `z` to a nearby point is at most `‖Df(z)‖² / (4 c) + c ‖x - z‖²`, up to an error that
comes from the variation of the derivative near `z`. When the derivative is bounded, the quadratic
term absorbs the increment to a distant point once `c` is large. The estimate therefore holds at
all points of the space at once:

* `Differentiable.norm_sub_le_of_dist_fderiv_lt`: the estimate at one point `z`, with explicit
  constants;
* `Differentiable.eventually_norm_sub_le_of_uniformContinuous_fderiv`: if the derivative is bounded
  and uniformly continuous, then for every `ε > 0` and all large `c`,
  `‖f x - f z‖ ≤ (‖Df(z)‖² + ε) / (4 c) + c ‖x - z‖²` for all `x` and `z`.

For real `f`, this bounds the supremal convolution `sup_x (f x - c ‖x - z‖²)` from above to first
order in `1 / c`, which is how gradients enter in the passage from Prékopa–Leindler inequalities to
Poincaré and logarithmic Sobolev inequalities.
-/

public section

open Filter Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {L : ℝ}

/-- Let `f` be a differentiable map whose derivative is bounded by `L` and is within `η` of its
value at `z` at distance less than `δ` from `z`. If `L ≤ c δ`, then the increment of `f` from `z`
is at most `(‖Df(z)‖ + η)² / (4 c)`, up to the quadratic term `c ‖x - z‖²`. -/
theorem Differentiable.norm_sub_le_of_dist_fderiv_lt (hf : Differentiable ℝ f)
    (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) {z : E} {η δ c : ℝ} (hc : 0 < c)
    (hδ : ∀ x, dist x z < δ → dist (fderiv ℝ f x) (fderiv ℝ f z) < η) (hcδ : L ≤ c * δ) (x : E) :
    ‖f x - f z‖ ≤ (‖fderiv ℝ f z‖ + η) ^ 2 / (4 * c) + c * ‖x - z‖ ^ 2 := by
  rcases lt_or_ge (dist x z) δ with hlt | hge
  · -- Nearby points: the derivative on the ball is within `η` of its value at `z`.
    have hb : ‖f x - f z‖ ≤ (‖fderiv ℝ f z‖ + η) * ‖x - z‖ := by
      refine (convex_ball z δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun y _ ↦ hf y) (fun y hy ↦ ?_)
        (Metric.mem_ball_self (dist_nonneg.trans_lt hlt)) (Metric.mem_ball.2 hlt)
      have h := (hδ y hy).le
      rw [dist_eq_norm] at h
      linarith [norm_le_norm_add_norm_sub' (fderiv ℝ f y) (fderiv ℝ f z)]
    have hsq : 0 ≤ (‖fderiv ℝ f z‖ + η - 2 * c * ‖x - z‖) ^ 2 / (4 * c) := by positivity
    have heq : (‖fderiv ℝ f z‖ + η) ^ 2 / (4 * c) + c * ‖x - z‖ ^ 2 -
        (‖fderiv ℝ f z‖ + η) * ‖x - z‖ =
        (‖fderiv ℝ f z‖ + η - 2 * c * ‖x - z‖) ^ 2 / (4 * c) := by
      field_simp
      ring
    linarith
  · -- Distant points: the quadratic term dominates the Lipschitz bound.
    have hb : ‖f x - f z‖ ≤ L * ‖x - z‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun y _ ↦ hf y) (fun y _ ↦ hL y) (mem_univ _) (mem_univ _)
    rw [dist_eq_norm] at hge
    have hLc : L ≤ c * ‖x - z‖ := hcδ.trans (by gcongr)
    have h₀ : 0 ≤ (‖fderiv ℝ f z‖ + η) ^ 2 / (4 * c) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hLc (norm_nonneg (x - z))]

/-- If the derivative of `f` is bounded and uniformly continuous, then for every `ε > 0` and all
large `c`, every increment of `f` satisfies
`‖f x - f z‖ ≤ (‖Df(z)‖² + ε) / (4 c) + c ‖x - z‖²`. -/
theorem Differentiable.eventually_norm_sub_le_of_uniformContinuous_fderiv
    (hf : Differentiable ℝ f) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    (huc : UniformContinuous (fderiv ℝ f)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, ∀ x z,
      ‖f x - f z‖ ≤ (‖fderiv ℝ f z‖ ^ 2 + ε) / (4 * c) + c * ‖x - z‖ ^ 2 := by
  -- Choose `η` with `(a + η)² ≤ a² + ε` for all `0 ≤ a ≤ L`.
  obtain ⟨η, hη₀, hη⟩ : ∃ η : ℝ, 0 < η ∧ η * (2 * L + η) < ε := by
    have hcont : Tendsto (fun η : ℝ ↦ η * (2 * L + η)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and (hcont.eventually (gt_mem_nhds hε))).exists
  obtain ⟨δ, hδ₀, hδ⟩ := Metric.uniformContinuous_iff.1 huc η hη₀
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (L / δ)] with c hc hcδ x z
  refine (hf.norm_sub_le_of_dist_fderiv_lt hL hc (fun x hx ↦ hδ hx)
    ((div_le_iff₀ hδ₀).1 hcδ) x).trans ?_
  gcongr
  nlinarith [hL z]
