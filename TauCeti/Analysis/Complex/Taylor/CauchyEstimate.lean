/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Cauchy bounds for Taylor coefficients

On each smaller concentric disc, the coefficients of a holomorphic function satisfy a uniform
geometric upper bound, which can be compared with the contribution of an isolated pole.

In several variables, `TauCeti.exists_norm_iteratedFDeriv_le_of_analyticOnNhd_ball` gives Cauchy
estimates for all iterated derivatives at once: on concentric balls `closedBall c r ⊆ ball c R`
of an arbitrary complex normed space, the `k`-th derivative on the smaller ball of a holomorphic
map bounded by `M` on the larger one is at most `C * M`, with `C` depending only on `k`, `r` and
`R`. It follows by induction on `k` from the first-order estimate
`TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le`, halving the gap between the radii at each
step.
-/

public section

open Metric

/-- The norm of the `k`-th Taylor coefficient at the centre of a holomorphic disc is bounded by
`M / r ^ k` at every strictly smaller positive radius `r`, with one `M` for all `k`. -/
theorem DifferentiableOn.exists_norm_iteratedDeriv_div_factorial_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {z : ℂ} {r R : ℝ} (hf : DifferentiableOn ℂ f (ball z R))
    (hr : 0 < r) (hrR : r < R) :
    ∃ M : ℝ, ∀ k : ℕ, ‖iteratedDeriv k f z‖ / k.factorial ≤ M / r ^ k := by
  have hsub := closedBall_subset_ball (x := z) hrR
  obtain ⟨M, hM⟩ := (isCompact_sphere z r).exists_bound_of_continuousOn
    (hf.continuousOn.mono (sphere_subset_closedBall.trans hsub))
  refine ⟨M, fun k ↦ (div_le_iff₀ (by positivity)).2 ?_⟩
  calc
    ‖iteratedDeriv k f z‖ ≤ k.factorial * M / r ^ k :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr (hf.diffContOnCl_ball hsub) hM
    _ = M / r ^ k * k.factorial := by ring

namespace TauCeti

/-- **Uniform Cauchy estimates on concentric balls.** For `r < R` and every order `k` there is a
constant `C`, depending only on `k`, `r` and `R`, such that every holomorphic map on `ball c R`
bounded there by `M` has `k`-th derivative at most `C * M` on `closedBall c r`. -/
theorem exists_norm_iteratedFDeriv_le_of_analyticOnNhd_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (k : ℕ) {c : E} {r R : ℝ} (h : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → F) (M : ℝ),
      AnalyticOnNhd ℂ f (ball c R) → (∀ y ∈ ball c R, ‖f y‖ ≤ M) →
      ∀ y ∈ closedBall c r, ‖iteratedFDeriv ℂ k f y‖ ≤ C * M := by
  induction k generalizing r R with
  | zero =>
    refine ⟨1, by positivity, fun f M _ hM y hy ↦ ?_⟩
    simpa using hM y (closedBall_subset_ball h hy)
  | succ k ih =>
    -- Bound the `k`-th derivative on the intermediate ball of radius `ρ`, then apply the
    -- first-order Cauchy estimate to it on balls of radius `ρ - r` about points of
    -- `closedBall c r`.
    let ρ := (r + R) / 2
    have hrρ : r < ρ := by dsimp [ρ]; linarith
    have hρR : ρ < R := by dsimp [ρ]; linarith
    obtain ⟨C, hC, hbound⟩ := ih hρR
    refine ⟨2 * C / (ρ - r), by positivity, fun f M hf hM y hy ↦ ?_⟩
    have hsub : ball y (ρ - r) ⊆ ball c ρ :=
      ball_subset_ball' (by linarith [mem_closedBall.mp hy])
    have ha := hf.iteratedFDeriv_of_isOpen isOpen_ball k
    rw [← norm_fderiv_iteratedFDeriv]
    exact (norm_fderiv_le_of_forall_mem_ball_norm_le
      (ha.differentiableOn.mono (hsub.trans (ball_subset_ball hρR.le))) (sub_pos.mpr hrρ)
      (fun z hz ↦ hbound f M hf hM z (ball_subset_closedBall (hsub hz)))).trans_eq (by ring)

end TauCeti
