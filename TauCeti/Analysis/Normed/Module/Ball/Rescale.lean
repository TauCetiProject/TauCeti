/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Balls under rescaling, and balls of half the norm

In a real seminormed space, the rescaling `w ↦ c + ε • w` with `ε > 0` maps the ball of radius
`r` about `0` into the ball of radius `ε r` about `c` (`TauCeti.add_smul_mem_ball`), and likewise
for closed balls and spheres with `ε ≥ 0` (`TauCeti.add_smul_mem_closedBall`,
`TauCeti.add_smul_mem_sphere`); conversely `x ↦ ε⁻¹ • (x - c)` maps the ball of radius `ε r`
about `c` into the ball of radius `r` about `0` (`TauCeti.inv_smul_sub_mem_ball_zero`). It maps
the ball of radius `‖w₀‖ - 1` about `w₀` into the annulus of radii `ε` and `2 ε ‖w₀‖` about `c`
(`TauCeti.mapsTo_add_smul_ball_norm_sub_one`). It maps the closed ball of radius `r` about `0`
into a ball about `z₀` once `c` is close to `z₀` (`TauCeti.add_smul_mem_ball_of_mem_ball`,
`TauCeti.add_smul_mem_closedBall_of_mem_closedBall`).
It maps the ball of radius `r` about `z` onto the ball of radius `ε r` about `c + ε • z`
(`TauCeti.image_add_smul_ball`), and along scales `ε → 0` and centres `c → z₀` these balls
eventually lie in any given ball about `z₀` (`TauCeti.eventually_ball_add_smul_subset_ball`). Along
scales `ε` that merely converge and centres `x → z₀` in any pseudometric space, the balls of
radius `ε r` about `x` eventually do for some small `r`
(`TauCeti.exists_mem_Ioc_eventually_ball_mul_subset_ball`).

The ball of radius `‖z - z₀‖ / 2` about a point `z ≠ z₀` stays away from `z₀` and within
`2 ‖z - z₀‖` of it (`TauCeti.ball_half_norm_sub_subset`), and the ball of radius `‖z‖ / 2` about
`z` lies outside the closed ball of radius `‖z‖ / 2` about `0`
(`TauCeti.ball_half_norm_subset`). These are the discs on which decay estimates at a puncture and
at infinity are applied.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c w : E} {ε r : ℝ}

/-- The rescaling `w ↦ c + ε • w`, `ε > 0`, maps the ball of radius `r` about `0` into the ball of
radius `ε r` about `c`. -/
theorem add_smul_mem_ball (hε : 0 < ε) (hw : w ∈ ball 0 r) : c + ε • w ∈ ball c (ε * r) := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
  exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hw) hε

/-- The rescaling `w ↦ c + ε • w`, `ε > 0`, maps the ball of radius `‖w₀‖ - 1` about `w₀` into
the annulus of radii `ε` and `2 ε ‖w₀‖` about `c`: the points of that ball have norm between `1`
and `2 ‖w₀‖`. -/
theorem mapsTo_add_smul_ball_norm_sub_one (hε : 0 < ε) (w₀ : E) :
    MapsTo (fun w ↦ c + ε • w) (ball w₀ (‖w₀‖ - 1)) (ball c (ε * (2 * ‖w₀‖)) \ ball c ε) := by
  intro y hy
  have hy' : ‖y - w₀‖ < ‖w₀‖ - 1 := mem_ball_iff_norm.1 hy
  have hd : ‖c + ε • y - c‖ = ε * ‖y‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
  refine ⟨mem_ball_iff_norm.2 (hd ▸ mul_lt_mul_of_pos_left
    (by linarith [norm_le_insert' y w₀]) hε), fun hb ↦ ?_⟩
  rw [mem_ball_iff_norm, hd] at hb
  nlinarith [mul_lt_mul_of_pos_left
    (show 1 < ‖y‖ by linarith [norm_sub_norm_le w₀ y, norm_sub_rev w₀ y]) hε]

/-- The rescaling `w ↦ c + ε • w`, `ε ≥ 0`, maps the closed ball of radius `r` about `0` into the
closed ball of radius `ε r` about `c`. -/
theorem add_smul_mem_closedBall (hε : 0 ≤ ε) (hw : w ∈ closedBall 0 r) :
    c + ε • w ∈ closedBall c (ε * r) := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hε

/-- The rescaling `w ↦ c + ε • w`, `ε ≥ 0`, maps the sphere of radius `r` about `0` into the
sphere of radius `ε r` about `c`. -/
theorem add_smul_mem_sphere (hε : 0 ≤ ε) (hw : w ∈ sphere 0 r) :
    c + ε • w ∈ sphere c (ε * r) := by
  rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε,
    ← mem_sphere_zero_iff_norm.1 hw]

/-- The rescaling `x ↦ ε⁻¹ • (x - c)`, `ε > 0`, maps the ball of radius `ε r` about `c` into the
ball of radius `r` about `0`. -/
theorem inv_smul_sub_mem_ball_zero {x : E} (hε : 0 < ε) (hx : x ∈ ball c (ε * r)) :
    ε⁻¹ • (x - c) ∈ ball (0 : E) r := by
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε,
    ← dist_eq_norm]
  exact mem_ball.1 hx

/-- The rescaling `w ↦ c + ε • w`, `ε ≥ 0`, maps the closed ball of radius `r` about `0` into the
closed ball of radius `s + ε r` about `z₀`, for a centre `c` in the closed ball of radius `s` about
`z₀`. -/
theorem add_smul_mem_closedBall_of_mem_closedBall {z₀ : E} {s : ℝ} (hc : c ∈ closedBall z₀ s)
    (hε : 0 ≤ ε) (hw : w ∈ closedBall 0 r) : c + ε • w ∈ closedBall z₀ (s + ε * r) := by
  have h := add_smul_mem_closedBall (c := c) hε hw
  rw [mem_closedBall] at hc h ⊢
  linarith [dist_triangle (c + ε • w) c z₀]

/-- The rescaling `w ↦ c + ε • w`, `ε ≥ 0`, maps the closed ball of radius `r` about `0` into the
ball of radius `s + ε r` about `z₀`, for a centre `c` in the ball of radius `s` about `z₀`. -/
theorem add_smul_mem_ball_of_mem_ball {z₀ : E} {s : ℝ} (hc : c ∈ ball z₀ s) (hε : 0 ≤ ε)
    (hw : w ∈ closedBall 0 r) : c + ε • w ∈ ball z₀ (s + ε * r) := by
  have h := add_smul_mem_closedBall (c := c) hε hw
  rw [mem_ball] at hc ⊢
  rw [mem_closedBall] at h
  linarith [dist_triangle (c + ε • w) c z₀]

/-- The rescaling `w ↦ c + ε • w`, `ε > 0`, maps the ball of radius `r` about `z` onto the ball of
radius `ε r` about `c + ε • z`. -/
theorem image_add_smul_ball (hε : 0 < ε) (z : E) (r : ℝ) :
    (fun w ↦ c + ε • w) '' ball z r = ball (c + ε • z) (ε * r) := by
  have h : (fun w ↦ c + ε • w) = (IsometryEquiv.addLeft c) ∘ (ε • ·) := rfl
  rw [h, image_comp, image_smul, smul_ball hε.ne', Real.norm_of_nonneg hε.le,
    IsometryEquiv.image_ball]
  rfl

/-- Along scales `ε → 0` and centres `c → z₀`, the ball of radius `ε r` about `c + ε • w`
eventually lies in the ball of radius `δ > 0` about `z₀`, for any `w` and `r`. -/
theorem eventually_ball_add_smul_subset_ball {ι : Type*} {l : Filter ι} {ε : ι → ℝ} {c : ι → E}
    {z₀ : E} {δ : ℝ} (hδ : 0 < δ) (hε : Tendsto ε l (𝓝 0)) (hc : Tendsto c l (𝓝 z₀)) (w : E)
    (r : ℝ) : ∀ᶠ n in l, ball (c n + ε n • w) (ε n * r) ⊆ ball z₀ δ := by
  have hlim : Tendsto (fun n ↦ dist (c n + ε n • w) z₀ + ε n * r) l (𝓝 0) := by
    have h₁ : Tendsto (fun n ↦ c n + ε n • w) l (𝓝 z₀) := by
      simpa using hc.add (hε.smul_const w)
    simpa using (tendsto_iff_dist_tendsto_zero.1 h₁).add (hε.mul_const r)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
  exact ball_subset_ball' (by linarith)

/-- In a pseudometric space, along scales `ε → ε₀` and centres `x → z₀`, some radius
`0 < r ≤ r₀` makes the balls of radius `ε r` about `x` eventually lie in the ball of radius
`δ > 0` about `z₀`. Unlike `TauCeti.eventually_ball_add_smul_subset_ball`, the scales need not
tend to `0`. -/
theorem exists_mem_Ioc_eventually_ball_mul_subset_ball {X ι : Type*} [PseudoMetricSpace X]
    {l : Filter ι} {ε : ι → ℝ} {x : ι → X} {z₀ : X} {ε₀ δ r₀ : ℝ} (hε : Tendsto ε l (𝓝 ε₀))
    (hx : Tendsto x l (𝓝 z₀)) (hδ : 0 < δ) (hr₀ : 0 < r₀) :
    ∃ r ∈ Ioc 0 r₀, ∀ᶠ n in l, ball (x n) (ε n * r) ⊆ ball z₀ δ := by
  set r := min r₀ (δ / (2 * (|ε₀| + 1)))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  refine ⟨r, ⟨hr, min_le_left _ _⟩, ?_⟩
  -- The limit `ε₀ r` of the radii is at most `δ / 2`.
  have hlt : 0 + ε₀ * r < δ := by
    have h₁ : |ε₀| * r ≤ |ε₀| * (δ / (2 * (|ε₀| + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
    have h₂ : |ε₀| * (δ / (2 * (|ε₀| + 1))) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg ε₀]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self ε₀) hr.le]
  have hlim : Tendsto (fun n ↦ dist (x n) z₀ + ε n * r) l (𝓝 (0 + ε₀ * r)) :=
    (tendsto_iff_dist_tendsto_zero.1 hx).add (hε.mul_const r)
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with n hn
  exact ball_subset_ball' (by linarith)

end Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The ball of radius `‖z‖ / 2` about a point `z` with `‖z‖ > 2 max T 0` lies outside the closed
balls of radii `‖z‖ / 2` and `T` about `0`. -/
theorem ball_half_norm_subset {z : E} {T : ℝ} (hz : 2 * max T 0 < ‖z‖) :
    ball z (‖z‖ / 2) ⊆ (closedBall 0 (‖z‖ / 2))ᶜ ∩ (closedBall 0 T)ᶜ := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have h₁ : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_add_le (z - y) y
  rw [norm_sub_rev] at h₁
  have hT := le_max_left T 0
  refine ⟨?_, ?_⟩ <;> simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] <;>
    linarith

/-- The ball of radius `‖z - z₀‖ / 2` about a point `z` of the punctured ball
`ball z₀ (R / 2) \ {z₀}` lies in the punctured ball `ball z₀ R \ {z₀}` and in the ball of radius
`2 ‖z - z₀‖` about `z₀`. -/
theorem ball_half_norm_sub_subset {E : Type*} [NormedAddCommGroup E] {z z₀ : E} {R : ℝ}
    (hz : z ∈ ball z₀ (R / 2) \ {z₀}) :
    ball z (‖z - z₀‖ / 2) ⊆ (ball z₀ R \ {z₀}) ∩ ball z₀ (2 * ‖z - z₀‖) := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have hz' : ‖z - z₀‖ < R / 2 := by simpa [dist_eq_norm] using hz.1
  have h₁ : ‖y - z₀‖ ≤ ‖y - z‖ + ‖z - z₀‖ := by simpa using norm_add_le (y - z) (z - z₀)
  have h₂ : ‖z - z₀‖ ≤ ‖z - y‖ + ‖y - z₀‖ := by simpa using norm_add_le (z - y) (y - z₀)
  rw [norm_sub_rev z y] at h₂
  have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    linarith
  · rintro rfl
    rw [sub_self, norm_zero] at h₂
    linarith
  · rw [mem_ball, dist_eq_norm]
    linarith

end TauCeti
