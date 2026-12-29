/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Topology.Semicontinuity.GammaConvergence
import TauCeti.Analysis.Convex.Quasiconvex

/-!
# Γ-convergence of quasiconvex functions

On a proper normed space, quasiconvexity replaces equicoercivity in the convergence of
minimizers. If quasiconvex functions `F n` Γ-converge to `f`, and `f` has a strict minimizer `x`,
then every sequence of points `p n` with `limsup F n (p n) ≤ f x`, in particular every sequence of
minimizers of the `F n`, converges to `x`: if `p n` stayed away from `x`, the segments from a
recovery sequence of `x` to `p n` would meet a fixed sphere around `x`, where quasiconvexity keeps
the values of `F n` low, and a cluster point on the sphere would contradict the strict minimality
of `x`.

## Main results

* `TauCeti.TendstoGamma.tendsto_of_limsup_le`: almost minimizers of quasiconvex functions converge
  to a strict minimizer of the Γ-limit.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

/-- **Convergence of almost minimizers without equicoercivity.** On a proper normed space let
eventually quasiconvex functions `F n` Γ-converge to `f`, and let `x` be a strict minimizer of `f`.
Then points `p n` with `limsup F n (p n) ≤ f x` converge to `x`. -/
theorem TendstoGamma.tendsto_of_limsup_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : ℕ → E → EReal} {f : E → EReal} (h : TendstoGamma F f)
    (hF : ∀ᶠ n in atTop, QuasiconvexOn ℝ univ (F n)) {x : E} (hx : ∀ y, y ≠ x → f x < f y)
    {p : ℕ → E} (hp : limsup (fun n ↦ F n (p n)) atTop ≤ f x) : Tendsto p atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  by_contra hfar
  rw [not_eventually] at hfar
  obtain ⟨u, hu, hle⟩ := h.exists_tendsto_limsup_le x
  -- Infinitely often the segment from `u n` to `p n` meets the sphere around `x` of radius `ε`.
  have hsphere : ∃ᶠ n in atTop, ∃ q ∈ sphere x ε, F n q ≤ max (F n (u n)) (F n (p n)) := by
    refine (hfar.and_eventually (hF.and (hu.eventually (ball_mem_nhds x hε)))).mono ?_
    rintro n ⟨hpn, hFn, hun⟩
    obtain ⟨q, hq, hqε⟩ := (convex_segment (𝕜 := ℝ) (u n) (p n)).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (continuous_id.dist continuous_const).continuousOn
      ⟨(mem_ball.1 hun).le, not_lt.1 hpn⟩
    exact ⟨q, hqε, hFn.le_max_of_mem_segment (mem_univ _) (mem_univ _) hq⟩
  obtain ⟨φ, hφ, hφq⟩ := extraction_of_frequently_atTop hsphere
  choose q hq hqle using hφq
  obtain ⟨q₀, hq₀, ψ, hψ, hψq⟩ := (isCompact_sphere x ε).tendsto_subseq hq
  have hlt : f x < f q₀ := hx q₀ fun h₀ ↦ by simp [h₀, hε.ne] at hq₀
  obtain ⟨c, hxc, hcq⟩ := exists_between hlt
  -- Along the subsequence the values at the points of the sphere are below `c < f q₀`.
  have hlow : ∀ᶠ n in atTop, max (F n (u n)) (F n (p n)) < c :=
    ((eventually_lt_of_limsup_lt (hle.trans_lt hxc)).and
      (eventually_lt_of_limsup_lt (hp.trans_lt hxc))).mono fun _ hn ↦ max_lt hn.1 hn.2
  have hφψ := (hφ.comp hψ).tendsto_atTop
  refine hcq.not_ge (((h.comp hφψ).le_liminf hψq).trans ?_)
  exact (liminf_le_liminf ((hφψ.eventually hlow).mono fun k hk ↦
    (hqle (ψ k)).trans hk.le)).trans_eq (liminf_const c)

end TauCeti
