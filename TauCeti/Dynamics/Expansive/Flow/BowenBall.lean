/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Expansive.Flow.Basic
public import TauCeti.Dynamics.Flow.DynamicalDistance
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

/-!
# Two-sided Bowen balls of expansive flows

For a Bowen–Walters expansive flow `g`, the points whose orbit stays close to that of `x` at all
real times lie on a short orbit segment through `x`
(`TauCeti.IsExpansiveFlow.exists_twoSidedBowenBall_subset`). On a compact space every time-`t` map
therefore has topological entropy `0` on the two-sided Bowen balls of small radius
(`TauCeti.IsExpansiveFlow.exists_coverEntropy_twoSidedBowenBall_eq_zero`).

For a flow by isometries the two-sided Bowen balls are the closed balls, so such a flow is not
expansive when points off an orbit accumulate at one of its points.

## Main results

* `TauCeti.IsExpansiveFlow.exists_twoSidedBowenBall_subset`: for every `η > 0` there is `ε > 0`
  with `g.twoSidedBowenBall x ε ⊆ (g · x) '' Icc (-η) η` for every `x`.
* `TauCeti.IsExpansiveFlow.exists_coverEntropy_twoSidedBowenBall_eq_zero`: every time-`t` map has
  entropy `0` on the two-sided Bowen balls of small radius.
* `TauCeti.IsExpansiveFlow.exists_window`: finite time windows for Bowen–Walters expansiveness.
* `TauCeti.not_isExpansiveFlow_of_isometry`: a flow by isometries is not expansive when points off
  the orbit of `x` accumulate at `x`.

## References

* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), §2.5, (2.12)–(2.13), and Proposition 3.3.
* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331, Example 1.6.
-/

public section

open Dynamics Filter Set Topology
open scoped Uniformity

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X}

/-- **Two-sided Bowen balls of an expansive flow are short orbit segments.** For every `η > 0`
there is `ε > 0` such that every point whose orbit stays within `ε` of that of `x` at all times is
`g u x` for some `|u| ≤ η`. -/
theorem IsExpansiveFlow.exists_twoSidedBowenBall_subset (h : IsExpansiveFlow g) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε > 0, ∀ x, g.twoSidedBowenBall x ε ⊆ (fun u ↦ g u x) '' Icc (-η) η := by
  obtain ⟨δ, hδ, hsep⟩ := isExpansiveFlow_iff.1 h η hη
  refine ⟨δ / 2, half_pos hδ, fun x y hy ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := hsep x y id continuous_id rfl fun t ↦
    (g.mem_twoSidedBowenBall_iff.1 hy t).trans_lt (half_lt_self hδ)
  exact ⟨u, abs_le.1 hu.le, rfl⟩

/-- A flow by isometries is not expansive if points off the orbit of `x` accumulate at `x`. For
instance a linear flow on the torus of dimension at least two is not expansive. -/
theorem not_isExpansiveFlow_of_isometry (hg : ∀ s, Isometry (g s)) {x : X}
    (hx : ∃ᶠ y in 𝓝 x, y ∉ g.orbit x) : ¬ IsExpansiveFlow g := by
  intro h
  obtain ⟨ε, hε, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  obtain ⟨y, hy, hyε⟩ := (hx.and_eventually (Metric.closedBall_mem_nhds x hε)).exists
  rw [g.orbit_eq_range] at hy
  refine hy (image_subset_range _ _ (hsub x ?_))
  rwa [g.twoSidedBowenBall_of_isometry hg]

/-- **An expansive flow has no entropy on two-sided Bowen balls of small radius.** For an expansive
flow on a compact space there is `ε > 0` such that every time-`t` map has topological entropy `0`
on every set `g.twoSidedBowenBall x ε`. -/
theorem IsExpansiveFlow.exists_coverEntropy_twoSidedBowenBall_eq_zero [CompactSpace X]
    (h : IsExpansiveFlow g) :
    ∃ ε > 0, ∀ t x, coverEntropy (g t) (g.twoSidedBowenBall x ε) = 0 := by
  obtain ⟨ε, hε, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  exact ⟨ε, hε, fun t x ↦ g.coverEntropy_twoSidedBowenBall_eq_zero isCompact_Icc hε.le (hsub x) t⟩

/-- **Finite-window form of Bowen–Walters expansiveness.** On a compact space, for every `η > 0`
there is `ε > 0` such that for every `ρ > 0` there is `m : ℕ` with: any two points staying `ε`-close
on `[-m, m]` satisfy `dist y (g u x) < ρ` for some `u ∈ [-η, η]`. -/
theorem IsExpansiveFlow.exists_window [CompactSpace X] (h : IsExpansiveFlow g) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε > 0, ∀ ρ > 0, ∃ m : ℕ, ∀ x y,
      (∀ t ∈ Icc (-(m : ℝ)) m, dist (g t x) (g t y) ≤ ε) →
        ∃ u ∈ Icc (-η) η, dist y (g u x) < ρ := by
  obtain ⟨ε, hε, hsub⟩ := h.exists_twoSidedBowenBall_subset hη
  exact ⟨ε, hε, fun _ hρ ↦ g.exists_forall_exists_mem_dist_lt_of_twoSidedBowenBall_subset hsub hρ⟩

end TauCeti
