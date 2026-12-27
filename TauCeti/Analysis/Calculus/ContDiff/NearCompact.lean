/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform estimates near a compact set

A function that is continuous at the points of a compact set `K` moves points close to `K` by a
uniformly small amount (`IsCompact.eventually_forall_dist_lt`): the second point need not lie in
`K`. For a `C¹` map on an open neighbourhood of `K` this applies to the map and to its derivative
(`ContDiffOn.eventually_forall_norm_fderiv_sub_lt`).
-/

public section

open Filter Metric Set
open scoped Topology ContDiff

/-- Let `f` be continuous at the points of a compact set `K`. For every `ε > 0` and all small
`ρ > 0`, a point `y` at distance less than `ρ` from a point `x` of `K` satisfies
`dist (f y) (f x) < ε`. -/
theorem IsCompact.eventually_forall_dist_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ∀ x ∈ K, ContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ y ∈ ball x ρ, dist (f y) (f x) < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt f hf (Metric.dist_mem_uniformity hε))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ x hx y hy
  rw [dist_comm]
  exact h ((mem_ball'.1 hy).trans hρ.2) hx

/-- Let `f` be `C¹` on an open set `O` which contains the compact set `K`. For every `ε > 0` and all
small `ρ > 0`, a point `y` at distance less than `ρ` from a point `x` of `K` lies in `O`, and the
values and the derivatives of `f` at `x` and `y` differ by less than `ε`. -/
theorem ContDiffOn.eventually_forall_norm_fderiv_sub_lt {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    {K O : Set E} (hf : ContDiffOn 𝕜 1 f O) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ y ∈ ball x ρ,
      y ∈ O ∧ ‖f y - f x‖ < ε ∧ ‖fderiv 𝕜 f y - fderiv 𝕜 f x‖ < ε := by
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_thickening_subset_open hO hKO
  filter_upwards [Ioo_mem_nhdsGT hδ,
    hK.eventually_forall_dist_lt
      (fun x hx ↦ hf.continuousOn.continuousAt (hO.mem_nhds (hKO hx))) hε,
    hK.eventually_forall_dist_lt (fun x hx ↦ (hf.continuousOn_fderiv_of_isOpen hO
      le_rfl).continuousAt (hO.mem_nhds (hKO hx))) hε] with ρ hρ h₁ h₂ x hx y hy
  refine ⟨hδO (mem_thickening_iff.2 ⟨x, hx, (mem_ball.1 hy).trans hρ.2⟩), ?_, ?_⟩
  · simpa only [dist_eq_norm] using h₁ x hx y hy
  · simpa only [dist_eq_norm] using h₂ x hx y hy
