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

/-- **Finite-window form of the two-sided Bowen ball containment.** If on a compact space every
two-sided Bowen ball of radius `δ` lies in the orbit segment over `[-α, α]`, then for every `η > 0`
there is `m : ℕ` such that points `δ`-close over `[-m, m]` lie within `η` of a point on the same
orbit segment over `[-α, α]`. -/
theorem _root_.Flow.exists_forall_exists_mem_Icc_dist_lt [CompactSpace X] {δ α η : ℝ}
    (hsub : ∀ x, g.twoSidedBowenBall x δ ⊆ (fun u ↦ g u x) '' Icc (-α) α) (hη : 0 < η) :
    ∃ m : ℕ, ∀ x y : X, (∀ t ∈ Icc (-(m : ℝ)) m, dist (g t x) (g t y) ≤ δ) →
      ∃ u ∈ Icc (-α) α, dist (g u x) y < η := by
  by_contra! hall
  choose x y hxy hfar using hall
  obtain ⟨⟨a, b⟩, -, hab⟩ :=
    (isCompact_univ (X := X × X)).exists_mapClusterPt (f := atTop) (u := fun m ↦ (x m, y m))
      (by simp)
  have hmem : b ∈ g.twoSidedBowenBall a δ := by
    rw [g.mem_twoSidedBowenBall_iff]
    intro t
    have hcl : IsClosed {p : X × X | dist (g t p.1) (g t p.2) ≤ δ} :=
      isClosed_le (((g.continuous_toFun t).comp continuous_fst).dist
        ((g.continuous_toFun t).comp continuous_snd)) continuous_const
    refine hcl.mem_of_mapClusterPt hab ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |t|] with m hm
    exact hxy m t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  obtain ⟨u, hu, rfl⟩ := hsub a hmem
  have hcl : IsClosed {p : X × X | η ≤ dist (g u p.1) p.2} :=
    isClosed_le continuous_const (((g.continuous_toFun u).comp continuous_fst).dist continuous_snd)
  have hle : η ≤ dist (g u a) (g u a) :=
    hcl.mem_of_mapClusterPt hab (.of_forall fun m ↦ hfar m u hu)
  rw [dist_self] at hle
  exact hη.not_ge hle

/-- If two-sided Bowen balls of radius `δ` lie in orbit segments over `[-α, α]` and the orbit
segment of a compact set `K` over `[-α, α]` lies in an open set `U`, then for all large `m` and
all `n > 2 * m`, points `δ`-close over `[0, n]` with `g m x ∈ K` satisfy `g m y ∈ U`. -/
theorem _root_.Flow.exists_forall_mem_isOpen_of_twoSidedBowenBall_subset [CompactSpace X]
    {δ α : ℝ} (hsub : ∀ x, g.twoSidedBowenBall x δ ⊆ (fun u ↦ g u x) '' Icc (-α) α)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : Function.uncurry g.toFun '' (Icc (-α) α ×ˢ K) ⊆ U) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n : ℕ, 2 * m < n → ∀ x y : X,
      (∀ t ∈ Icc (0 : ℝ) n, dist (g t x) (g t y) ≤ δ) → g m x ∈ K → g m y ∈ U := by
  have hK' : IsCompact (Function.uncurry g.toFun '' (Icc (-α) α ×ˢ K)) :=
    (isCompact_Icc.prod hK).image g.cont'
  obtain ⟨η, hη, hηU⟩ := hK'.exists_thickening_subset_open hU hKU
  obtain ⟨m₀, hm₀⟩ := g.exists_forall_exists_mem_Icc_dist_lt hsub hη
  refine ⟨m₀, fun m hm n hn x y hxy hxK ↦ ?_⟩
  obtain ⟨u, hu, huy⟩ := hm₀ (g m x) (g m y) fun t ht ↦ by
    rw [← g.map_add, ← g.map_add]
    refine hxy (t + m) ⟨by linarith [ht.1, Nat.cast_le (α := ℝ).2 hm], ?_⟩
    have hm' : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
    have hmn : (2 * m : ℝ) ≤ n := by exact_mod_cast hn.le
    linarith [ht.2]
  exact hηU (Metric.mem_thickening_iff.2 ⟨g u (g m x), ⟨(u, g m x), ⟨hu, hxK⟩, rfl⟩,
    by rwa [dist_comm]⟩)

end TauCeti
