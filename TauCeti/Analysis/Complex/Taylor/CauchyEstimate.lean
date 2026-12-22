/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Liouville
public import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.IteratedFDeriv
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Cauchy bounds for Taylor coefficients

On each smaller concentric disc, the coefficients of a holomorphic function satisfy a uniform
geometric upper bound, which can be compared with the contribution of an isolated pole.
If the function is bounded on the entire open disc, then
`DifferentiableOn.norm_iteratedDeriv_le_of_forall_mem_ball_norm_le` gives the Cauchy estimate
at the full radius without assuming continuity at the boundary, and
`DifferentiableOn.norm_coeff_taylorSeries_le_of_forall_mem_ball_norm_le` gives the corresponding
bound for `TauCeti.taylorSeries` coefficients.

In several variables, `TauCeti.exists_norm_iteratedFDeriv_le_of_analyticOnNhd_ball` gives Cauchy
estimates for all iterated derivatives at once: on concentric balls `closedBall c r ⊆ ball c R`
of an arbitrary complex normed space, the `k`-th derivative on the smaller ball of a holomorphic
map bounded by `M` on the larger one is at most `C * M`, with `C` depending only on `k`, `r` and
`R`. It follows by induction on `k` from the first-order estimate
`TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le`, halving the gap between the radii at each
step.
-/

public section

open Filter Metric Set
open scoped Topology

/-- **Cauchy’s estimate on an open disc.** If `f` is holomorphic on `ball c R` with `R > 0` and
`‖f z‖ ≤ C` throughout that disc, then `‖iteratedDeriv n f c‖ ≤ n.factorial * C / R ^ n`. -/
theorem DifferentiableOn.norm_iteratedDeriv_le_of_forall_mem_ball_norm_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} {c : ℂ} {R C : ℝ} (hf : DifferentiableOn ℂ f (ball c R)) (hR : 0 < R)
    (hC : ∀ z ∈ ball c R, ‖f z‖ ≤ C) (n : ℕ) :
    ‖iteratedDeriv n f c‖ ≤ n.factorial * C / R ^ n := by
  apply (le_div_iff₀ (pow_pos hR n)).mpr
  have hcont : Continuous (fun r : ℝ ↦ ‖iteratedDeriv n f c‖ * r ^ n) := by fun_prop
  apply le_of_tendsto ((hcont.tendsto R).mono_left nhdsWithin_le_nhds :
    Tendsto (fun r : ℝ ↦ ‖iteratedDeriv n f c‖ * r ^ n) (𝓝[<] R) _)
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  have hd : DiffContOnCl ℂ f (ball c r) :=
    hf.diffContOnCl_ball (closedBall_subset_ball hr.2)
  have hbound (z : ℂ) (hz : z ∈ sphere c r) : ‖f z‖ ≤ C :=
    hC z (sphere_subset_ball hr.2 hz)
  exact (le_div_iff₀ (pow_pos hr.1 n)).mp
    (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr.1 hd hbound)

/-- **Cauchy's estimate for Taylor coefficients on an open disc.** For a holomorphic map into
a complex Banach space, the iterated divided differences at the centre are bounded by
`M / R ^ n` when `M` bounds the function on the open disc of radius `R > 0`. -/
theorem DifferentiableOn.norm_iterate_dslope_le_of_forall_mem_ball_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {c : ℂ} {R M : ℝ} (hf : DifferentiableOn ℂ f (ball c R)) (hR : 0 < R)
    (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖(Function.swap dslope c)^[n] f c‖ ≤ M / R ^ n := by
  obtain ⟨p, hp⟩ := hf.analyticAt (ball_mem_nhds c hR)
  have hle := hf.norm_iteratedDeriv_le_of_forall_mem_ball_norm_le hR hM n
  rw [← hp.factorial_smul_coeff, ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast,
    mul_div_assoc] at hle
  rw [hp.iterate_dslope_apply_eq_coeff]
  exact le_of_mul_le_mul_left hle (by positivity)

/-- For a holomorphic function into a complete normed algebra bounded by `M` on an open disc of
radius `R > 0`, the `n`-th coefficient of its Taylor series at the centre is bounded by
`M / R ^ n`. -/
theorem DifferentiableOn.norm_coeff_taylorSeries_le_of_forall_mem_ball_norm_le
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {f : ℂ → A} {c : ℂ} {R M : ℝ} (hf : DifferentiableOn ℂ f (ball c R)) (hR : 0 < R)
    (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖PowerSeries.coeff n (TauCeti.taylorSeries f c)‖ ≤ M / R ^ n := by
  rw [TauCeti.coeff_taylorSeries]
  exact hf.norm_iterate_dslope_le_of_forall_mem_ball_norm_le hR hM n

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

namespace Complex

/-- A boundary bound on a nonempty sphere is nonnegative. -/
theorem nonneg_of_forall_mem_sphere_norm_le {E : Type*} [SeminormedAddCommGroup E]
    (H : ℂ → E) {ρ M : ℝ} (hρ : 0 ≤ ρ)
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M) : 0 ≤ M := by
  refine (norm_nonneg (H (ρ : ℂ))).trans (hM (ρ : ℂ) ?_)
  rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

/-- A Cauchy boundary bound controls each Banach-valued Taylor term on a smaller disc. -/
theorem norm_taylorCoeff_smul_pow_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (H : ℂ → E) (ρ M r : ℝ) (hρ : 0 < ρ)
    (hH : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (n : ℕ) (q : ℂ) (hq : ‖q‖ ≤ r) :
    ‖((n.factorial : ℂ)⁻¹ * q ^ n) • iteratedDeriv n H 0‖ ≤ M * (r / ρ) ^ n := by
  have hc := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hH hM
  have hM0 := nonneg_of_forall_mem_sphere_norm_le H hρ.le hM
  have hr : 0 ≤ r := (norm_nonneg q).trans hq
  have hfac : (0 : ℝ) < n.factorial := by positivity
  calc
    _ = ‖iteratedDeriv n H 0‖ / n.factorial * ‖q‖ ^ n := by
      simp only [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      ring
    _ ≤ (n.factorial * M / ρ ^ n) / n.factorial * r ^ n := by gcongr
    _ = M * (r / ρ) ^ n := by
      rw [div_pow]
      field_simp [ne_of_gt hfac, ne_of_gt hρ]

end Complex
