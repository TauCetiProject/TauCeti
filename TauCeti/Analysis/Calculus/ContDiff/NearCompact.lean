/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Uniform estimates for a `C¹` map near a compact set

The values and the derivatives of a `C¹` map on an open neighbourhood of a compact set `K` change by
a uniformly small amount between a point of `K` and the points close to it, which need not lie in
`K` (`ContDiffOn.eventually_forall_norm_fderiv_sub_lt`). This is the case of a single map in the
estimates for compact families `IsCompact.exists_pos_forall_dist_lt` and
`IsCompact.exists_pos_forall_norm_fderiv_sub_le`.
-/

public section

open Filter Metric Set
open scoped Topology

/-- Let `f` be `C¹` on an open set `O` which contains the compact set `K`. For every `ε > 0` and all
small `ρ > 0`, a point `y` at distance less than `ρ` from a point `x` of `K` lies in `O`, and the
values and the derivatives of `f` at `x` and `y` differ by less than `ε`. -/
theorem ContDiffOn.eventually_forall_norm_fderiv_sub_lt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K O : Set E}
    (hf : ContDiffOn ℝ 1 f O) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ y ∈ ball x ρ,
      y ∈ O ∧ ‖f y - f x‖ < ε ∧ ‖fderiv ℝ f y - fderiv ℝ f x‖ < ε := by
  have hfK (x : E) (hx : x ∈ K) : ContDiffAt ℝ 1 (fun q : E × E ↦ f q.2) (x, id x) :=
    (hf.contDiffAt (hO.mem_nhds (hKO hx))).snd''
  obtain ⟨δ₀, hδ₀, h₀⟩ := hK.exists_thickening_subset_open hO hKO
  obtain ⟨δ₁, hδ₁, h₁⟩ := hK.exists_pos_forall_dist_lt continuousOn_id
    (fun x hx ↦ (hfK x hx).continuousAt) hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hK.exists_pos_forall_norm_fderiv_sub_le (F := fun _ ↦ f) hfK
    continuousOn_id (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ (lt_min hδ₁ hδ₂))] with ρ hρ x hx y hy
  simp only [mem_Ioo, lt_min_iff] at hρ
  have hy' := mem_ball.1 hy
  refine ⟨h₀ (mem_thickening_iff.2 ⟨x, hx, hy'.trans hρ.2.1⟩), ?_,
    (h₂ x hx y ?_).trans_lt (half_lt_self hε)⟩
  · simpa only [dist_eq_norm, id] using h₁ x hx y (hy'.trans hρ.2.2.1)
  · rw [← dist_eq_norm]
    exact (hy'.trans hρ.2.2.2).le
