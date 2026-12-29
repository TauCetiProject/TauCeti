/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Topology.Compactness.Compact

/-!
# Locally uniform convergence of derivatives in a parameter

Let `D i : X × ℝ → F` tend to `0` locally uniformly. Without further information the partial
derivatives `∂D i / ∂y` need not converge. They do when they are Hölder continuous in `y`, locally
uniformly in the other variables and eventually in `i`: on an interval of length `2 δ`, a function
bounded by `M` whose derivative is `(C, β)`-Hölder has derivative at most `2 M / δ + C δ ^ β`
(`HolderOnWith.norm_le_of_hasDerivWithinAt_Icc`), so the derivatives tend to `0`
locally uniformly on `X × ℝ`
(`TendstoLocallyUniformly.deriv_zero_of_hasDerivAt_of_holderOnWith`).

Applied to differences `F i - f`, this passes from the locally uniform convergence of a family of
kernels to that of its partial derivatives.
-/

public section

open Filter Topology Set
open scoped NNReal

variable {X F ι : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter ι} {D D' : ι → X × ℝ → F}

/-- **Locally uniform convergence of partial derivatives.** If `D i → 0` locally uniformly on
`X × ℝ`, and the partial derivatives `D' i` of `D i` in the real variable are `β`-Hölder in that
variable with a positive exponent `β`, with a constant that near each point can be chosen
eventually independent of `i`, then `D' i → 0` locally uniformly on `X × ℝ`. -/
theorem TendstoLocallyUniformly.deriv_zero_of_hasDerivAt_of_holderOnWith {β : ℝ≥0} (hβ : 0 < β)
    (hD : TendstoLocallyUniformly D 0 l)
    (hderiv : ∀ᶠ i in l, ∀ x y, HasDerivAt (fun y ↦ D i (x, y)) (D' i (x, y)) y)
    (hhol : ∀ p, ∃ C : ℝ≥0, ∃ t ∈ 𝓝 p, ∀ᶠ i in l, ∀ x,
      HolderOnWith C β (fun y ↦ D' i (x, y)) {y | (x, y) ∈ t}) :
    TendstoLocallyUniformly D' 0 l := by
  rw [Metric.tendstoLocallyUniformly_iff] at hD ⊢
  rintro ε hε ⟨x₀, y₀⟩
  obtain ⟨C, t, ht, hC⟩ := hhol (x₀, y₀)
  -- a scale `δ` at which the Hölder error is at most `ε / 2`
  have hgauge : Tendsto (fun δ : ℝ ↦ (C : ℝ) * δ ^ (β : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (β : ℝ) (.inr β.coe_nonneg)).tendsto.const_mul
      (C : ℝ)
    rw [Real.zero_rpow (by exact_mod_cast hβ.ne'), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 ht
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.1 hv
  obtain ⟨δ, hδC, hδ, hδr⟩ :=
    ((hgauge.eventually (gt_mem_nhds (half_pos hε))).and (Ioo_mem_nhdsGT (half_pos hr))).exists
  -- the functions are at most `ε δ / 8` on a neighbourhood of `{x₀} × [y₀ - r, y₀ + r]`
  obtain ⟨U, hUo, hU, hD'⟩ := (isCompact_singleton.prod isCompact_Icc)
    |>.exists_isOpen_eventually_forall (K := {x₀} ×ˢ Icc (y₀ - r) (y₀ + r))
      fun p _ ↦ hD (ε * δ / 8) (by positivity) p
  obtain ⟨u', v', hu', -, hxu', hv', huv'⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hUo hU
  refine ⟨(u ∩ u') ×ˢ Metric.ball y₀ (r / 2), prod_mem_nhds
    (inter_mem hu (hu'.mem_nhds (hxu' rfl))) (Metric.ball_mem_nhds y₀ (half_pos hr)), ?_⟩
  filter_upwards [hderiv, hC, hD'] with i hi hCi hDi
  rintro ⟨x, y⟩ ⟨⟨hxu, hxu'⟩, hy⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  have hsub : Icc (y - δ) (y + δ) ⊆ Metric.ball y₀ r := fun z hz ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2, hy.1, hy.2]
  have h := ((hCi x).mono fun z hz ↦ huv ⟨hxu, hrv (hsub hz)⟩).norm_le_of_hasDerivWithinAt_Icc
    (fun z _ ↦ (hi x z).hasDerivWithinAt)
    (fun z hz ↦ by simpa using (hDi (x, z) (huv' ⟨hxu', hv'
      (Metric.ball_subset_closedBall.trans_eq Real.closedBall_eq_Icc (hsub hz))⟩)).le)
    hδ (by linarith) (t := y) ⟨by linarith, by linarith⟩
  have h8 : 2 * (ε * δ / 8) / δ = ε / 4 := by
    field_simp
    ring
  rw [h8] at h
  simpa using h.trans_lt (by linarith)
