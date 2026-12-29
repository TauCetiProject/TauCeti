/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Increments bounded by the squared derivative and a quadratic penalty

By Young's inequality, `‖Df(z)‖ r ≤ ‖Df(z)‖² / (4 c) + c r²`. So the increment of a differentiable
map from `z` to a nearby point is at most `‖Df(z)‖² / (4 c) + c ‖x - z‖²`, up to an error that
comes from the variation of the norm of the derivative near `z`. When the derivative is bounded, the
quadratic term absorbs the increment to a distant point once `c` is large. The estimate therefore
holds at all points of the space at once:

* `Differentiable.norm_sub_le_of_norm_fderiv_le_add`: the estimate at one point `z`, with explicit
  constants;
* `Differentiable.norm_sub_le_of_norm_fderiv_le_add_midpoint`: the increment between two points,
  estimated by the derivative at their midpoint;
* `Differentiable.eventually_norm_sub_le_of_uniformContinuous_norm_fderiv`: if the norm of the
  derivative is bounded and uniformly continuous, then for every `ε > 0` and all large `c`,
  `‖f x - f z‖ ≤ (‖Df(z)‖² + ε) / (4 c) + c ‖x - z‖²` for all `x` and `z`.

For real `f`, this bounds the supremal convolution `sup_x (f x - c ‖x - z‖²)` from above to first
order in `1 / c`, which is how gradients enter in the passage from Prékopa–Leindler inequalities to
Poincaré and logarithmic Sobolev inequalities.

## References

The separate treatment of nearby and distant points is extracted from the midpoint estimate in the
proof of the Poincaré inequality in `TauCeti.Probability.Concentration.Poincare.StrongConvex`, which
is adapted from LML (https://github.com/anhhuyalex/LML at commit
17b73482f81dcb13d3aa15f20212dd7fcdfef6e2), file
`LeanMachineLearning/ForMathlib/Probability/Moments/LogConcave/Poincare.lean`.
-/

public section

open Filter Set

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : E → F} {L : ℝ}

/-- Let `f` be a differentiable map whose derivative is bounded by `L`, and by `‖Df(z)‖ + η` at
distance less than `δ` from `z`. If `L ≤ c δ`, then the increment of `f` from `z` is at most
`(‖Df(z)‖ + η)² / (4 c)`, up to the quadratic term `c ‖x - z‖²`. -/
theorem Differentiable.norm_sub_le_of_norm_fderiv_le_add (hf : Differentiable 𝕜 f)
    (hL : ∀ x, ‖fderiv 𝕜 f x‖ ≤ L) {z : E} {η δ c : ℝ} (hc : 0 < c)
    (hδ : ∀ x, dist x z < δ → ‖fderiv 𝕜 f x‖ ≤ ‖fderiv 𝕜 f z‖ + η) (hcδ : L ≤ c * δ) (x : E) :
    ‖f x - f z‖ ≤ (‖fderiv 𝕜 f z‖ + η) ^ 2 / (4 * c) + c * ‖x - z‖ ^ 2 := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  rcases lt_or_ge (dist x z) δ with hlt | hge
  · -- Nearby points: the derivative on the ball is at most `‖Df(z)‖ + η`.
    have hb : ‖f x - f z‖ ≤ (‖fderiv 𝕜 f z‖ + η) * ‖x - z‖ :=
      (convex_ball z δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := 𝕜)
        (fun y _ ↦ hf y) (fun y hy ↦ hδ y hy)
        (Metric.mem_ball_self (dist_nonneg.trans_lt hlt)) (Metric.mem_ball.2 hlt)
    have hyoung := two_mul_le_add_mul_sq (a := ‖x - z‖) (b := (‖fderiv 𝕜 f z‖ + η) / 2) hc
    have heq : c⁻¹ * ((‖fderiv 𝕜 f z‖ + η) / 2) ^ 2 = (‖fderiv 𝕜 f z‖ + η) ^ 2 / (4 * c) := by
      field_simp
      norm_num
    linarith
  · -- Distant points: the quadratic term dominates the Lipschitz bound.
    have hb : ‖f x - f z‖ ≤ L * ‖x - z‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := 𝕜)
        (fun y _ ↦ hf y) (fun y _ ↦ hL y) (mem_univ _) (mem_univ _)
    rw [dist_eq_norm] at hge
    have hLc : L ≤ c * ‖x - z‖ := hcδ.trans (by gcongr)
    have h₀ : 0 ≤ (‖fderiv 𝕜 f z‖ + η) ^ 2 / (4 * c) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hLc (norm_nonneg (x - z))]

/-- Let `f` be a differentiable map whose derivative is bounded by `L`, and by `‖Df(m)‖ + η` at
distance less than `δ` from the midpoint `m` of `x` and `y`. If `L ≤ c δ`, then the increment of `f`
between `x` and `y` is at most `(‖Df(m)‖ + η)² / (2 c)`, up to the quadratic term
`c / 2 ‖x - y‖²`. -/
theorem Differentiable.norm_sub_le_of_norm_fderiv_le_add_midpoint [NormedSpace ℝ E]
    (hf : Differentiable 𝕜 f) (hL : ∀ x, ‖fderiv 𝕜 f x‖ ≤ L) {x y : E} {η δ c : ℝ} (hc : 0 < c)
    (hδ : ∀ w, dist w (midpoint ℝ x y) < δ →
      ‖fderiv 𝕜 f w‖ ≤ ‖fderiv 𝕜 f (midpoint ℝ x y)‖ + η) (hcδ : L ≤ c * δ) :
    ‖f x - f y‖ ≤
      (‖fderiv 𝕜 f (midpoint ℝ x y)‖ + η) ^ 2 / (2 * c) + c / 2 * ‖x - y‖ ^ 2 := by
  -- Add the increments from the midpoint to `x` and to `y`.
  have hx := hf.norm_sub_le_of_norm_fderiv_le_add hL hc hδ hcδ x
  have hy := hf.norm_sub_le_of_norm_fderiv_le_add hL hc hδ hcδ y
  rw [← dist_eq_norm x, dist_left_midpoint, dist_eq_norm, Real.norm_two] at hx
  rw [← dist_eq_norm y, dist_right_midpoint, dist_eq_norm, Real.norm_two] at hy
  rw [← dist_eq_norm] at hx hy ⊢
  refine ((dist_triangle_right _ _ _).trans (add_le_add hx hy)).trans_eq ?_
  field_simp
  ring

/-- If the norm of the derivative of `f` is bounded and uniformly continuous, then for every `ε > 0`
and all large `c`, every increment of `f` satisfies
`‖f x - f z‖ ≤ (‖Df(z)‖² + ε) / (4 c) + c ‖x - z‖²`. -/
theorem Differentiable.eventually_norm_sub_le_of_uniformContinuous_norm_fderiv
    (hf : Differentiable 𝕜 f) (hL : ∀ x, ‖fderiv 𝕜 f x‖ ≤ L)
    (huc : UniformContinuous fun x ↦ ‖fderiv 𝕜 f x‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, ∀ x z,
      ‖f x - f z‖ ≤ (‖fderiv 𝕜 f z‖ ^ 2 + ε) / (4 * c) + c * ‖x - z‖ ^ 2 := by
  -- Choose `η` with `(a + η)² ≤ a² + ε` for all `0 ≤ a ≤ L`.
  obtain ⟨η, hη₀, hη⟩ : ∃ η : ℝ, 0 < η ∧ η * (2 * L + η) < ε := by
    have hcont : Tendsto (fun η : ℝ ↦ η * (2 * L + η)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and (hcont.eventually (gt_mem_nhds hε))).exists
  obtain ⟨δ, hδ₀, hδ⟩ := Metric.uniformContinuous_iff.1 huc η hη₀
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (L / δ)] with c hc hcδ x z
  refine (hf.norm_sub_le_of_norm_fderiv_le_add hL (η := η) hc
    (fun x hx ↦ by linarith [(abs_lt.1 ((Real.dist_eq _ _).symm.trans_lt (hδ hx))).2])
    ((div_le_iff₀ hδ₀).1 hcδ) x).trans ?_
  gcongr
  nlinarith [hL z]
