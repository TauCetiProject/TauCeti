/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.Frontier

/-!
# Corkscrew balls and distances to submodules

An interior corkscrew condition on the frontier of a set gives balls of controlled size
throughout its closure.

For a bounded set `K` and a submodule `W`, the distances `infDist v W` with `v ∈ K` are bounded,
since each is at most `‖v‖`, so each of them is at most their supremum over `K`
(`Bornology.IsBounded.infDist_le_iSup_infDist`).

## Main results

* `TauCeti.exists_ball_subset_inter_ball_of_mem_closure`: if every ball of radius `ρ ≤ R` centred
  on `frontier s` contains a ball of radius `c ρ` in `s`, with `c ≤ 1`, then every ball of radius
  `r ≤ 2 R` centred in `closure s` contains a ball of radius `c r / 2` in `s`. This carries an
  interior corkscrew condition from the frontier of a domain to all points of its closure.
* `Bornology.IsBounded.infDist_le_iSup_infDist`: the distance of a point of a bounded set `K` to a
  submodule is at most the supremum of these distances over `K`.
-/

public section

namespace TauCeti

open Metric Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}

/-- **Corkscrew balls away from the frontier.** Let `s` be a set in a real seminormed space such
that every ball `B(y, ρ)` centred on its frontier, with `0 < ρ ≤ R`, contains a ball of radius
`c ρ` lying in `s`, where `c ≤ 1`. Then every ball `B(x, r)` centred in the closure of `s`, with
`0 < r ≤ 2 R`, contains a ball of radius `c r / 2` lying in `s`. -/
theorem exists_ball_subset_inter_ball_of_mem_closure {c R : ℝ} (hc : c ≤ 1)
    (hs : ∀ y ∈ frontier s, ∀ ρ, 0 < ρ → ρ ≤ R → ∃ w, ball w (c * ρ) ⊆ ball y ρ ∩ s)
    (hx : x ∈ closure s) {r : ℝ} (hr : 0 < r) (hrR : r ≤ 2 * R) :
    ∃ w, ball w (c / 2 * r) ⊆ ball x r ∩ s := by
  by_cases hsub : ball x (r / 2) ⊆ s
  · -- The ball `B(x, r / 2)` lies in `s`.
    have hball : ball x (c / 2 * r) ⊆ ball x (r / 2) := ball_subset_ball (by nlinarith)
    exact ⟨x, fun v hv => ⟨ball_subset_ball (by linarith) (hball hv), hsub (hball hv)⟩⟩
  · -- A frontier point `y` within `r / 2` of `x`, and the ball at `y` of scale `r / 2`.
    obtain ⟨u, hus, hux⟩ := Metric.mem_closure_iff.1 hx (r / 2) (half_pos hr)
    obtain ⟨y, hyx, hy⟩ := (convex_ball x (r / 2)).isPreconnected.inter_frontier_nonempty
      ⟨u, by rwa [mem_ball, dist_comm], hus⟩ (not_subset.1 hsub)
    obtain ⟨w, hw⟩ := hs y hy (r / 2) (half_pos hr) (by linarith)
    refine ⟨w, fun v hv => ?_⟩
    rw [show c / 2 * r = c * (r / 2) by ring] at hv
    obtain ⟨hvy, hvs⟩ := hw hv
    refine ⟨?_, hvs⟩
    rw [mem_ball] at hvy hyx ⊢
    linarith [dist_triangle v y x]

/-- The distance of a point of a bounded set `K` to a submodule `W` is at most the largest such
distance over `K`. -/
theorem _root_.Bornology.IsBounded.infDist_le_iSup_infDist {F 𝕜 : Type*}
    [SeminormedAddCommGroup F] [Semiring 𝕜] [Module 𝕜 F] {K : Set F} (hK : Bornology.IsBounded K)
    {v : F} (hv : v ∈ K) (W : Submodule 𝕜 F) :
    infDist v (W : Set F) ≤ ⨆ w : K, infDist (w : F) (W : Set F) := by
  obtain ⟨C, hC⟩ := hK.exists_norm_le
  refine le_ciSup (f := fun w : K ↦ infDist (w : F) (W : Set F)) ⟨C, ?_⟩ ⟨v, hv⟩
  rintro _ ⟨w, rfl⟩
  exact (infDist_le_norm_of_zero_mem W.zero_mem _).trans (hC w w.prop)

end TauCeti
