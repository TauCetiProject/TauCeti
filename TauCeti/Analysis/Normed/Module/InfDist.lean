/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.FiniteSpan
import TauCeti.Topology.Frontier

/-!
# Distance to the frontier of a set

In a real seminormed space, the distance from any point `x ∈ closure s` to `frontier s` equals its
distance to `sᶜ`, both in `ℝ≥0∞` (`TauCeti.infEDist_frontier_eq_infEDist_compl`) and in `ℝ`
(`TauCeti.infDist_frontier_eq_infDist_compl`).

One inequality holds topologically because `frontier s ⊆ closure sᶜ`. For the reverse inequality,
when `x ∈ s` and `y ∈ sᶜ`, the segment `segment ℝ x y` is preconnected and straddles `s`, so
`IsPreconnected.inter_frontier_nonempty` yields a point `p ∈ segment ℝ x y ∩ frontier s`, which is
no farther from `x` than `y` by `segment_subset_closedBall_left`; when `x ∈ closure s \ s`, `x`
already belongs to both `frontier s` and `sᶜ`. Because the argument compares infima directly along
segments rather than choosing a nearest complement point, neither completeness nor finite
dimensionality is required, unlike `exists_mem_frontier_infDist_compl_eq_dist`.

This identity converts boundary-distance statements (such as preservation of distance to
`frontier Ω` under holomorphic hulls in `TauCeti/Analysis/Complex/Runge/Hull.lean`) into
complement-distance statements amenable to separation by `(w - ζ)⁻¹` with `ζ ∈ Ωᶜ`.

For a bounded set `K` and a submodule `W`, the distances `infDist v W` with `v ∈ K` are bounded,
since each is at most `‖v‖`, so each of them is at most their supremum over `K`
(`Bornology.IsBounded.infDist_le_iSup_infDist`).

For topological complements `L` and `F`, the projection `Q` onto `F` along `L` is controlled by the
distance to `L`: `‖Q x‖ ≤ ‖Q‖ infDist x L`
(`Submodule.IsTopCompl.norm_projectionL_symm_apply_le_mul_infDist`), since `Q x = Q (x - a)` for
every `a ∈ L`.

## Main results

* `TauCeti.infEDist_frontier_eq_infEDist_compl`: for `x ∈ closure s`,
  `infEDist x (frontier s) = infEDist x sᶜ`.
* `TauCeti.infDist_frontier_eq_infDist_compl`: for `x ∈ closure s`,
  `infDist x (frontier s) = infDist x sᶜ`.
* `TauCeti.exists_ball_subset_inter_ball_of_mem_closure`: if every ball of radius `ρ ≤ R` centred
  on `frontier s` contains a ball of radius `c ρ` in `s`, with `c ≤ 1`, then every ball of radius
  `r ≤ 2 R` centred in `closure s` contains a ball of radius `c r / 2` in `s`. This carries an
  interior corkscrew condition from the frontier of a domain to all points of its closure.
* `Bornology.IsBounded.infDist_le_iSup_infDist`: the distance of a point of a bounded set `K` to a
  submodule is at most the supremum of these distances over `K`.
* `Submodule.IsTopCompl.norm_projectionL_symm_apply_le_mul_infDist`: the projection onto a
  complement of `L` along `L` is bounded by the distance to `L`.
-/

public section

namespace TauCeti

open Metric Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}

/-- For any point `x ∈ closure s` in a real seminormed space, the extended distance from `x` to
`frontier s` equals its extended distance to `sᶜ`. -/
theorem infEDist_frontier_eq_infEDist_compl (hx : x ∈ closure s) :
    infEDist x (frontier s) = infEDist x sᶜ := by
  refine le_antisymm ?_ ?_
  · by_cases hxs : x ∈ s
    · refine le_infEDist.mpr fun y hy => ?_
      obtain ⟨p, hp_seg, hp_fr⟩ :=
        (convex_segment x y).isPreconnected.inter_frontier_nonempty
          ⟨x, left_mem_segment ℝ x y, hxs⟩ ⟨y, right_mem_segment ℝ x y, hy⟩
      refine (infEDist_le_edist_of_mem hp_fr).trans ?_
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (dist_comm p x ▸ mem_closedBall.mp (segment_subset_closedBall_left x y hp_seg))
    · have hx_fr : x ∈ frontier s := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨hx, subset_closure (mem_compl hxs)⟩
      simp [infEDist_zero_of_mem hx_fr]
  · rw [← infEDist_closure]
    exact infEDist_anti fun _ hw => by
      rw [frontier_eq_closure_inter_closure] at hw
      exact hw.2

/-- For any point `x ∈ closure s` in a real seminormed space, the real distance from `x` to
`frontier s` equals its real distance to `sᶜ`. -/
theorem infDist_frontier_eq_infDist_compl (hx : x ∈ closure s) :
    infDist x (frontier s) = infDist x sᶜ := by
  rw [infDist, infDist, infEDist_frontier_eq_infEDist_compl hx]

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
  exact (W.infDist_le_norm _).trans (hC w w.prop)

end TauCeti

namespace Submodule.IsTopCompl

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {L F : Submodule 𝕜 E}

/-- The projection `Q` onto `F` along a topological complement `L` is bounded by the distance to
`L`: `‖Q x‖ ≤ ‖Q‖ infDist x L`. For `x = P x + Q x`, with `P` the projection onto `L` along `F`,
this bounds the component `x - P x` of `x` off `L`. -/
theorem norm_projectionL_symm_apply_le_mul_infDist (h : L.IsTopCompl F) (x : E) :
    ‖F.projectionL L h.symm x‖ ≤ ‖F.projectionL L h.symm‖ * Metric.infDist x (L : Set E) := by
  set Q := F.projectionL L h.symm
  -- `Q x = Q (x - a)` for every `a ∈ L`.
  have hle (a : E) (ha : a ∈ L) : ‖Q x‖ ≤ ‖Q‖ * dist x a := by
    have hQa : Q a = 0 := projectionL_apply_eq_zero_of_mem_right h.symm ha
    rw [dist_eq_norm, ← sub_zero (Q x), ← hQa, ← map_sub]
    exact Q.le_opNorm _
  rcases (norm_nonneg Q).eq_or_lt with hQ | hQ
  · simpa [← hQ] using hle 0 L.zero_mem
  · rw [← div_le_iff₀' hQ]
    exact (Metric.le_infDist ⟨0, L.zero_mem⟩).2 fun a ha ↦ by
      rw [div_le_iff₀' hQ]
      exact hle a ha

end Submodule.IsTopCompl
