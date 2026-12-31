/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.Order.OrderClosed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The closure and frontier of a domain inside a graph patch

Let `ν ≠ 0` be a vector of a real inner product space and `γ` a function invariant under translation
along `ν`. The region `{z | γ z < ⟪z, ν⟫}` lies above the graph `{z | ⟪z, ν⟫ = γ z}` of a function
over the hyperplane `ν^⊥`. A domain `Ω` has a *graph patch* on an open set `U` when

`U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}`,

which is how a domain with `C^k` boundary is described near a boundary point. Inside such a patch:

* every point on or above the graph lies in the closure of `Ω`
  (`TauCeti.inter_setOf_le_inner_subset_closure`); no regularity of `γ` is needed, since such a
  point `y` is the limit of the points `y + t ν`, `t > 0`, which lie strictly above it;
* if `γ` is continuous on `U`, the closure of `Ω` is the closed region `{z | γ z ≤ ⟪z, ν⟫}`
  (`TauCeti.inter_closure_eq_inter_setOf_le_inner`), and the frontier of `Ω` is the graph
  `{z | ⟪z, ν⟫ = γ z}` (`TauCeti.inter_frontier_eq_inter_setOf_inner_eq`); `Ω` need not be open,
  since the patch makes `U ∩ Ω` open. So a frontier point `x ∈ U` satisfies `γ x = ⟪x, ν⟫`
  (`TauCeti.apply_eq_inner_of_mem_frontier`), while a point `y ∈ U` lies in `Ω` exactly when
  `γ y < ⟪y, ν⟫` (`TauCeti.mem_iff_lt_inner_of_inter_eq`, with no hypothesis on `γ`);
* if `‖ν‖ = 1` and `γ` is `G`-Lipschitz, every segment from a point `x` on or above the graph to a
  point `x + ε ν + e` with `(1 + G) ‖e‖ ≤ ε` that stays in `U` lies in the closure of `Ω`
  (`TauCeti.segment_add_smul_add_subset_closure`): the graph rises by at most `G t ‖e‖` along
  the segment, while `⟪·, ν⟫` rises by at least `t (ε - ‖e‖)`. So in a patch on a ball, for a
  point `x` of the closure and small `ε` and `θ`, there is a point `p` within `ε` of `x` with all
  segments from `x` to the closed ball of radius `θ ε` about `p` in the closure
  (`TauCeti.exists_forall_segment_subset_closure_of_ball_subset`).

In the same Lipschitz setting, if `ε > 0` and the closed ball of radius `(2 G + 3) ε` about a point
`z` on or above the graph lies in `U`, then `z` sees a closed ball of radius `ε` inside `Ω` at
height `2 (G + 1) ε` above it (`TauCeti.closedBall_add_smul_subset_of_le_inner`). If moreover `U` is
open, then for a point `z` of the closure, under the same condition on `ε`, there is a closed ball
of radius `ε` inside `Ω` whose centre `y` is at distance `2 (G + 1) ε` from `z`, with the segment
`[z, y]` in the closure
(`TauCeti.exists_closedBall_subset_segment_subset_closure_of_inter_eq`). For a bounded set of a
proper space with such a patch at every frontier point this gives, by compactness, a uniform
interior ball condition: there are `κ` and `ε₀ > 0` such that every `x ∈ closure Ω` and every
`0 < ε ≤ ε₀`
admit a closed ball `B(y, ε) ⊆ Ω` with `‖x - y‖ ≤ κ ε` and the segment `[x, y]` in `closure Ω`
(`TauCeti.exists_closedBall_subset_segment_subset_closure`). Interpolation inequalities on balls
then extend up to the boundary of such a domain.

A set `Ω` has *Lipschitz graph boundary* (`Set.HasLipschitzGraphBoundary`) if it has such a patch,
on a ball and with `‖ν‖ = 1` and `γ` Lipschitz, at every frontier point. Such a set is open, as it
contains none of its frontier points (`Set.HasLipschitzGraphBoundary.isOpen`). A bounded such set
of a proper space satisfies a *uniform cone condition*
(`TauCeti.exists_forall_segment_subset_closure`): there are an aperture `θ ∈ (0, 1]` and a scale
`ε₀ > 0` such that for every `0 < ε ≤ ε₀`, every point `x` of `closure Ω` has a point `p` within
`ε` of it with all segments from `x` to the closed ball of radius `θ ε` about `p` inside
`closure Ω`. Interpolation inequalities up to the boundary use this
to reach a point of the boundary from inside the domain.

A set `Ω` has *`C¹` graph boundary* (`Set.HasC1GraphBoundary`) if it has such a patch, on a ball
and with `‖ν‖ = 1` and `γ` a `C¹` function with bounded derivative, at every frontier point. Such a
set has Lipschitz graph boundary (`Set.HasC1GraphBoundary.hasLipschitzGraphBoundary`). If it is
bounded in a proper space, finitely many charts cover its compact frontier, so the derivatives of
the height functions admit one common bound
(`Set.HasC1GraphBoundary.exists_forall_mem_frontier_norm_fderiv_le`). These
are the domains of global `W^{1,p}` regularity in
`TauCeti/Analysis/PDE/Regularity/Boundary/GraphGradientLp.lean`.

A set `Ω` has *`C^{1,1}` graph boundary* (`Set.HasC11GraphBoundary`) if it has such a patch, on a
ball and with `‖ν‖ = 1` and `γ` differentiable with bounded, Lipschitz derivative, at every
frontier point. Such a set has Lipschitz graph boundary
(`Set.HasC11GraphBoundary.hasLipschitzGraphBoundary`) and `C¹` graph boundary
(`Set.HasC11GraphBoundary.hasC1GraphBoundary`).
-/

public section

open Set Filter Topology Metric
open scoped InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U Ω : Set E} {ν : E}
  {γ : E → ℝ}

/-- Inside a graph patch `U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}` on an open set `U`, with `γ` invariant
along `ν ≠ 0`, every point on or above the graph of `γ` lies in the closure of `Ω`: such a point
`y` is the limit of the points `y + t ν`, `t > 0`, which lie strictly above it. -/
theorem inter_setOf_le_inner_subset_closure (hU : IsOpen U) (hν : ν ≠ 0)
    (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z) (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫_ℝ}) :
    U ∩ {z | γ z ≤ ⟪z, ν⟫_ℝ} ⊆ closure Ω := by
  rintro y ⟨hy, hle : γ y ≤ ⟪y, ν⟫_ℝ⟩
  -- Approach `y` along `ν` from above.
  have ht : Tendsto (fun t : ℝ => y + t • ν) (𝓝[>] 0) (𝓝 y) := by
    have h0 : Tendsto (fun t : ℝ => y + t • ν) (𝓝 0) (𝓝 (y + (0 : ℝ) • ν)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [ht (hU.mem_nhds hy), self_mem_nhdsWithin] with t htU htpos
  have hmem : y + t • ν ∈ U ∩ Ω := by
    rw [hΩ]
    refine ⟨htU, ?_⟩
    rw [mem_ofPred_eq, hγν, inner_add_left, real_inner_smul_left]
    have hνν : 0 < ⟪ν, ν⟫_ℝ := real_inner_self_pos.2 hν
    have ht0 : (0 : ℝ) < t := htpos
    linarith [mul_pos ht0 hνν]
  exact hmem.2

/-- Inside a graph patch `U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}` on an open set `U`, with `γ` continuous
on `U` and invariant along `ν ≠ 0`, the closure of `Ω` is the closed region on or above the graph
of `γ`. -/
theorem inter_closure_eq_inter_setOf_le_inner (hU : IsOpen U) (hν : ν ≠ 0)
    (hγ : ContinuousOn γ U) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫_ℝ}) :
    U ∩ closure Ω = U ∩ {z | γ z ≤ ⟪z, ν⟫_ℝ} :=
  Subset.antisymm
    (fun _ hy => ⟨hy.1, inter_closure_subset_setOf_le hU hγ
      (continuous_id.inner continuous_const).continuousOn hΩ hy⟩)
    (fun _ hy => ⟨hy.1, inter_setOf_le_inner_subset_closure hU hν hγν hΩ hy⟩)

/-- Inside a graph patch `U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}` on an open set `U`, with `γ` continuous
on `U` and invariant along `ν ≠ 0`, the frontier of `Ω` is the graph of `γ`. -/
theorem inter_frontier_eq_inter_setOf_inner_eq (hU : IsOpen U) (hν : ν ≠ 0)
    (hγ : ContinuousOn γ U) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫_ℝ}) :
    U ∩ frontier Ω = U ∩ {z | ⟪z, ν⟫_ℝ = γ z} := by
  have hcl := Set.ext_iff.1 (inter_closure_eq_inter_setOf_le_inner hU hν hγ hγν hΩ)
  -- The patch makes `U ∩ Ω` open, so its points are interior points of `Ω`.
  have hUΩ : IsOpen (U ∩ Ω) := by
    have hf : ContinuousOn (fun z => ⟪z, ν⟫_ℝ - γ z) U :=
      (continuous_id.inner continuous_const).continuousOn.sub hγ
    have := hf.isOpen_inter_preimage hU (isOpen_Ioi (a := (0 : ℝ)))
    rwa [hΩ, show {z | γ z < ⟪z, ν⟫_ℝ} = (fun z => ⟪z, ν⟫_ℝ - γ z) ⁻¹' Ioi 0 by
      ext; simp [sub_pos]]
  ext y
  constructor
  · rintro ⟨hy, hycl, hynΩ⟩
    have hle : γ y ≤ ⟪y, ν⟫_ℝ := ((hcl y).1 ⟨hy, hycl⟩).2
    -- A point of `U` strictly above the graph lies in the interior of `Ω`.
    refine ⟨hy, le_antisymm (not_lt.1 fun hlt => hynΩ ?_) hle⟩
    have hyΩ : y ∈ U ∩ Ω := hΩ ▸ ⟨hy, hlt⟩
    exact interior_maximal inter_subset_right hUΩ hyΩ
  · rintro ⟨hy, heq⟩
    refine ⟨hy, ((hcl y).2 ⟨hy, heq.ge⟩).2, fun hyΩ => ?_⟩
    -- A point of `U ∩ Ω` lies strictly above the graph.
    exact (((Set.ext_iff.1 hΩ y).1 ⟨hy, interior_subset hyΩ⟩).2 : γ y < ⟪y, ν⟫_ℝ).ne heq.symm

/-- Inside a graph patch `U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}` on an open set `U`, with `γ` continuous
on `U` and invariant along `ν ≠ 0`, a frontier point `x ∈ U` of `Ω` lies on the graph of `γ`. -/
theorem apply_eq_inner_of_mem_frontier (hU : IsOpen U) (hν : ν ≠ 0)
    (hγ : ContinuousOn γ U) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫_ℝ}) {x : E} (hxU : x ∈ U) (hx : x ∈ frontier Ω) :
    γ x = ⟪x, ν⟫_ℝ :=
  ((Set.ext_iff.1 (inter_frontier_eq_inter_setOf_inner_eq hU hν hγ hγν hΩ) x).1
    ⟨hxU, hx⟩).2.symm

/-- Inside a graph patch `U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}`, a point `y ∈ U` lies in `Ω` exactly
when it lies strictly above the graph of `γ`. -/
theorem mem_iff_lt_inner_of_inter_eq (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫_ℝ}) {y : E}
    (hy : y ∈ U) : y ∈ Ω ↔ γ y < ⟪y, ν⟫_ℝ := by
  simpa [hy] using Set.ext_iff.1 hΩ y

/-- **A ball above a point of a Lipschitz graph patch.** Let `U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}`
with `‖ν‖ = 1` and `γ` `G`-Lipschitz and invariant along `ν`. If `z` lies on or above the graph,
`ε > 0` and the closed ball of radius `(2 G + 3) ε` about `z` lies in `U`, then the closed ball of
radius `ε`
about the point `z + 2 (G + 1) ε ν` lies in `Ω`: over that ball the graph rises by at most `G ε`
above `γ z`, while `⟪·, ν⟫` stays above `⟪z, ν⟫ + (2 G + 1) ε`. -/
theorem closedBall_add_smul_subset_of_le_inner (hν : ‖ν‖ = 1) {G : ℝ≥0}
    (hγ : LipschitzWith G γ) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫_ℝ}) {z : E} (hz : γ z ≤ ⟪z, ν⟫_ℝ) {ε : ℝ}
    (hε : 0 < ε) (hU : closedBall z ((2 * G + 3) * ε) ⊆ U) :
    closedBall (z + (2 * (G + 1) * ε) • ν) ε ⊆ Ω := by
  set y := z + (2 * (G + 1) * ε) • ν
  have hG : (0 : ℝ) ≤ G := G.coe_nonneg
  have hyz : dist y z = 2 * (G + 1) * ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_of_nonneg (by
      positivity)]
  intro w hw
  rw [mem_closedBall] at hw
  have hwU : w ∈ U := hU (by
    rw [mem_closedBall]
    linarith [dist_triangle w y z])
  -- Over the ball the graph rises by at most `G ε`, and `⟪·, ν⟫` drops by at most `ε`.
  have hγw : γ w ≤ γ z + G * ε := by
    have h := hγ.dist_le_mul w y
    rw [Real.dist_eq, hγν] at h
    nlinarith [le_abs_self (γ w - γ z)]
  have hinner : ⟪y, ν⟫_ℝ - ε ≤ ⟪w, ν⟫_ℝ := by
    have h := abs_real_inner_le_norm (y - w) ν
    rw [hν, mul_one, ← dist_eq_norm, dist_comm, inner_sub_left] at h
    linarith [le_abs_self (⟪y, ν⟫_ℝ - ⟪w, ν⟫_ℝ)]
  have hy : ⟪y, ν⟫_ℝ = ⟪z, ν⟫_ℝ + 2 * (G + 1) * ε := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring
  have hmem : w ∈ U ∩ Ω := by
    rw [hΩ]
    refine ⟨hwU, ?_⟩
    rw [mem_ofPred_eq]
    nlinarith
  exact hmem.2

/-- **A ball above a point of the closure, in a Lipschitz graph patch.** Let
`U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}` on an open set `U`, with `‖ν‖ = 1` and `γ` `G`-Lipschitz and
invariant along `ν`. If `x ∈ closure Ω`, `ε > 0` and the closed ball of radius `(2 G + 3) ε` about
`x` lies in `U`, then there is a closed ball `B(y, ε) ⊆ Ω` with `‖x - y‖ = 2 (G + 1) ε` and the
segment `[x, y]` contained in `closure Ω`. -/
theorem exists_closedBall_subset_segment_subset_closure_of_inter_eq (hU : IsOpen U)
    (hν : ‖ν‖ = 1) {G : ℝ≥0} (hγ : LipschitzWith G γ) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫_ℝ}) {x : E} (hx : x ∈ closure Ω) {ε : ℝ} (hε : 0 < ε)
    (hxU : closedBall x ((2 * G + 3) * ε) ⊆ U) :
    ∃ y, closedBall y ε ⊆ Ω ∧ segment ℝ x y ⊆ closure Ω ∧ dist x y = 2 * (G + 1) * ε := by
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)
  have hcl := Set.ext_iff.1 (inter_closure_eq_inter_setOf_le_inner hU hν0
    hγ.continuous.continuousOn hγν hΩ)
  have hxle : γ x ≤ ⟪x, ν⟫_ℝ :=
    ((hcl x).1 ⟨hxU (mem_closedBall_self (by positivity)), hx⟩).2
  set y := x + (2 * (G + 1) * ε) • ν
  have hxy : dist x y = 2 * (G + 1) * ε := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one,
      Real.norm_of_nonneg (by positivity)]
  refine ⟨y, closedBall_add_smul_subset_of_le_inner hν hγ hγν hΩ hxle hε hxU, fun w hw => ?_,
    hxy⟩
  -- The segment stays in the ball about `x`, on or above the graph.
  have hwx : dist w x ≤ dist x y := (convex_closedBall x (dist x y)).segment_subset
    (mem_closedBall_self dist_nonneg) (by rw [mem_closedBall, dist_comm]) hw
  obtain ⟨θ, ⟨hθ0, -⟩, rfl⟩ := (segment_eq_image' ℝ x y ▸ hw :)
  refine ((hcl _).2 ⟨hxU (by rw [mem_closedBall]; linarith), ?_⟩).2
  beta_reduce
  rw [mem_ofPred_eq, add_sub_cancel_left, smul_smul, hγν, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hν]
  nlinarith [mul_nonneg hθ0 (by positivity : (0 : ℝ) ≤ 2 * (G + 1) * ε)]

/-- **A uniform interior ball condition.** Let `Ω` be a bounded subset of a finite-dimensional
(more generally, proper) real inner product space such that near each frontier point `x`,
`ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫}` for a unit vector `ν`, a radius `r > 0` and a
Lipschitz function `γ` invariant along `ν`. Then there are `κ` and `ε₀ > 0` such that for every
`x ∈ closure Ω` and every `0 < ε ≤ ε₀` there is a closed ball `B(y, ε) ⊆ Ω` with `‖x - y‖ ≤ κ ε`
and the segment `[x, y]` contained in `closure Ω`. -/
theorem exists_closedBall_subset_segment_subset_closure [ProperSpace E]
    (hbdry : ∀ x ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (G : ℝ≥0) (r : ℝ), ‖ν‖ = 1 ∧
      LipschitzWith G γ ∧ (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧ 0 < r ∧
      ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ})
    (hΩ : Bornology.IsBounded Ω) :
    ∃ κ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ closure Ω, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ y, closedBall y ε ⊆ Ω ∧ segment ℝ x y ⊆ closure Ω ∧ dist x y ≤ κ * ε := by
  choose! ν γ G r hν hγ hγν hr hpatch using hbdry
  -- Finitely many half-size patch balls cover the compact frontier.
  obtain ⟨t, htfr, hcov⟩ := (hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).elim_nhds_subcover (fun x => ball x (r x / 2))
      fun x hx => ball_mem_nhds x (half_pos (hr x hx))
  -- The rest of `closure Ω` is a compact subset of the interior of `Ω`.
  set K₀ : Set E := closure Ω \ ⋃ x ∈ t, ball x (r x / 2)
  have hK₀Ω : K₀ ⊆ interior Ω := fun z hz => by
    by_contra hzΩ
    exact hz.2 (hcov ⟨hz.1, hzΩ⟩)
  obtain ⟨δ, hδ, hδΩ⟩ := (hΩ.isCompact_closure.diff
    (isOpen_biUnion fun x _ => isOpen_ball)).exists_cthickening_subset_open isOpen_interior hK₀Ω
  -- The scale `ε₀`: at most `δ`, and small enough for every patch.
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ δ ∧ ∀ x ∈ t, ε ≤ r x / (2 * (2 * G x + 3)) :=
    eventually_nhdsWithin_of_eventually_nhds ((eventually_le_nhds hδ).and
      ((eventually_all_finset t).2 fun x hx => eventually_le_nhds (by
        have := hr x (htfr x hx)
        positivity)))
  obtain ⟨ε₀, ⟨hε₀δ, hε₀r⟩, hε₀⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨∑ x ∈ t, 2 * (G x + 1), ε₀, hε₀, fun x hx ε hε hεε₀ => ?_⟩
  by_cases hxt : x ∈ ⋃ i ∈ t, ball i (r i / 2)
  · -- Near the frontier, go up along `ν` inside a patch.
    obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.1 hxt
    have hfr := htfr i hit
    have hεr : (2 * G i + 3) * ε ≤ r i / 2 := by
      have h := (hεε₀.trans (hε₀r i hit))
      rw [le_div_iff₀ (by have := hr i hfr; positivity)] at h
      linarith
    obtain ⟨y, hy, hseg, hxy⟩ := exists_closedBall_subset_segment_subset_closure_of_inter_eq
      isOpen_ball (hν i hfr) (hγ i hfr) (hγν i hfr) (hpatch i hfr) hx hε fun w hw => by
        rw [mem_closedBall] at hw
        rw [mem_ball] at hxi ⊢
        linarith [dist_triangle w x i]
    refine ⟨y, hy, hseg, ?_⟩
    rw [hxy]
    gcongr
    exact Finset.single_le_sum (f := fun x => 2 * ((G x : ℝ) + 1)) (fun j _ => by positivity) hit
  · -- Away from the frontier, `x` is the centre of a ball in the interior of `Ω`.
    refine ⟨x, ((closedBall_subset_cthickening (E := K₀) ⟨hx, hxt⟩ ε).trans
      ((cthickening_mono (hεε₀.trans hε₀δ) K₀).trans hδΩ)).trans interior_subset, ?_, ?_⟩
    · rw [segment_same]
      exact singleton_subset_iff.2 hx
    · rw [dist_self]
      exact mul_nonneg (Finset.sum_nonneg fun j _ => by positivity) hε.le

/-- Inside a graph patch `U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}` on an open set `U`, with `‖ν‖ = 1` and
`γ` `G`-Lipschitz and invariant along `ν`, a segment from a point `x` on or above the graph to
`x + ε ν + e`, with `(1 + G) ‖e‖ ≤ ε`, lies in the closure of `Ω` as soon as it lies in `U`. -/
theorem segment_add_smul_add_subset_closure (hU : IsOpen U) (hν : ‖ν‖ = 1) {G : ℝ≥0}
    (hγ : LipschitzWith G γ) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫_ℝ}) {x e : E} {ε : ℝ} (hx : γ x ≤ ⟪x, ν⟫_ℝ)
    (he : (1 + G) * ‖e‖ ≤ ε) (hseg : segment ℝ x (x + ε • ν + e) ⊆ U) :
    segment ℝ x (x + ε • ν + e) ⊆ closure Ω := by
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)
  intro y hy
  refine inter_setOf_le_inner_subset_closure hU hν0 hγν hΩ ⟨hseg hy, ?_⟩
  rw [segment_eq_image'] at hy
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hy
  -- Along the segment the graph rises by at most `G t ‖e‖`, while `⟪·, ν⟫` rises by at least
  -- `t (ε - ‖e‖)`.
  have hsplit : x + t • (x + ε • ν + e - x) = (x + t • e) + (t * ε) • ν := by module
  have hγle : γ (x + t • e) ≤ γ x + G * (t * ‖e‖) := by
    have := hγ.dist_le_mul (x + t • e) x
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      at this
    linarith [le_abs_self (γ (x + t • e) - γ x)]
  have hinner : ⟪x + t • e + (t * ε) • ν, ν⟫_ℝ = ⟪x, ν⟫_ℝ + t * ⟪e, ν⟫_ℝ + t * ε := by
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν]
    ring
  have heν : -‖e‖ ≤ ⟪e, ν⟫_ℝ := by
    have := abs_real_inner_le_norm e ν
    rw [hν, mul_one] at this
    linarith [neg_abs_le ⟪e, ν⟫_ℝ]
  simp only [mem_ofPred_eq]
  rw [hsplit, hγν, hinner]
  nlinarith [mul_le_mul_of_nonneg_left he ht0, mul_le_mul_of_nonneg_left heν ht0]

open Metric in
/-- **The cone condition in a graph patch.** Inside a graph patch on `ball x₀ r`, with `‖ν‖ = 1` and
`γ` `G`-Lipschitz and invariant along `ν`, let `x ∈ closure Ω` with `ball x η ⊆ ball x₀ r`. If
`0 < 2 ε < η` and `(1 + G) θ ≤ 1`, then there is a point `p` with `dist x p ≤ ε` such that every
segment from `x` to a point of `closedBall p (θ ε)` lies in `closure Ω`. -/
theorem exists_forall_segment_subset_closure_of_ball_subset (hν : ‖ν‖ = 1) {G : ℝ≥0}
    (hγ : LipschitzWith G γ) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z) {x₀ : E} {r : ℝ}
    (hΩ : ball x₀ r ∩ Ω = ball x₀ r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) {x : E} (hx : x ∈ closure Ω)
    {η ε θ : ℝ} (hη : ball x η ⊆ ball x₀ r) (hε : 0 < ε) (hεη : 2 * ε < η)
    (hθG : (1 + G) * θ ≤ 1) :
    ∃ p, dist x p ≤ ε ∧ ∀ z ∈ closedBall p (θ * ε), segment ℝ x z ⊆ closure Ω := by
  have hηpos : 0 < η := by linarith
  have hθ1 : θ ≤ 1 := by
    rcases le_or_gt 0 θ with hθ | hθ
    · nlinarith [G.coe_nonneg]
    · linarith
  refine ⟨x + ε • ν, by simp [norm_smul, hν, abs_of_pos hε], fun z hz => ?_⟩
  have hz' : z = x + ε • ν + (z - (x + ε • ν)) := by abel
  have he : ‖z - (x + ε • ν)‖ ≤ θ * ε := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hGe : (1 + G) * ‖z - (x + ε • ν)‖ ≤ ε := by
    calc (1 + G) * ‖z - (x + ε • ν)‖ ≤ (1 + G) * (θ * ε) := by gcongr
      _ = ((1 + G) * θ) * ε := by ring
      _ ≤ 1 * ε := by gcongr
      _ = ε := one_mul ε
  have hzx : dist z x < η := by
    have hpx : dist (x + ε • ν) x = ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_of_nonneg hε.le]
    nlinarith [dist_triangle z (x + ε • ν) x, mem_closedBall.1 hz]
  have hseg : segment ℝ x z ⊆ ball x₀ r :=
    ((convex_ball x η).segment_subset (mem_ball_self hηpos) (mem_ball.2 hzx)).trans hη
  -- `x` lies in the closure of `Ω` inside the patch, so on or above the graph.
  have hxγ : γ x ≤ ⟪x, ν⟫_ℝ :=
    ((Set.ext_iff.1 (inter_closure_eq_inter_setOf_le_inner isOpen_ball
      (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)) hγ.continuous.continuousOn hγν hΩ)
      x).1 ⟨hη (mem_ball_self hηpos), hx⟩).2
  rw [hz'] at hseg ⊢
  exact segment_add_smul_add_subset_closure isOpen_ball hν hγ hγν hΩ hxγ hGe hseg

end TauCeti

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric in
/-- A set `Ω` has **Lipschitz graph boundary** if near every point `x` of its frontier, in some
ball `B(x, r)`, it is the region `{z | γ z < ⟪z, ν⟫}` above the graph of a Lipschitz function over
the hyperplane `ν^⊥`: `ν` is a unit vector and `γ` is a `G`-Lipschitz function invariant
along `ν`. -/
def HasLipschitzGraphBoundary (Ω : Set E) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (G : ℝ≥0) (r : ℝ), ‖ν‖ = 1 ∧ LipschitzWith G γ ∧
    (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧ 0 < r ∧ ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}

open Metric in
/-- A set has Lipschitz graph boundary exactly when every frontier point has a ball in which the
set is the region above the graph of a Lipschitz function. -/
theorem hasLipschitzGraphBoundary_iff {Ω : Set E} :
    Ω.HasLipschitzGraphBoundary ↔ ∀ x ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (G : ℝ≥0) (r : ℝ),
      ‖ν‖ = 1 ∧ LipschitzWith G γ ∧ (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧ 0 < r ∧
      ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ} :=
  Iff.rfl

open Metric in
/-- A set with Lipschitz graph boundary is open: near each frontier point `x` it is the open region
above the graph of a continuous function, so it cannot contain `x`. -/
theorem HasLipschitzGraphBoundary.isOpen {Ω : Set E} (h : Ω.HasLipschitzGraphBoundary) :
    IsOpen Ω := by
  refine disjoint_frontier_iff_isOpen.1 (Set.disjoint_left.2 fun x hx hxΩ => hx.2 ?_)
  obtain ⟨ν, γ, G, r, -, hγ, -, hr, hpatch⟩ := hasLipschitzGraphBoundary_iff.1 h x hx
  refine mem_interior.2 ⟨ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}, hpatch ▸ inter_subset_right,
    isOpen_ball.inter (isOpen_lt hγ.continuous (continuous_id.inner continuous_const)), ?_⟩
  exact hpatch ▸ ⟨mem_ball_self hr, hxΩ⟩

open Metric in
/-- A set `Ω` has **`C¹` graph boundary** if near every point `x` of its frontier, in some ball
`B(x, r)`, it is the region `{z | γ z < ⟪z, ν⟫}` above the graph of a `C¹` function over the
hyperplane `ν^⊥`: `ν` is a unit vector and `γ` is a `C¹` function invariant along `ν` whose
derivative is bounded by `G`. -/
def HasC1GraphBoundary (Ω : Set E) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (G : ℝ≥0) (r : ℝ), ‖ν‖ = 1 ∧ ContDiff ℝ 1 γ ∧
    (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧ (∀ z, ‖fderiv ℝ γ z‖ ≤ G) ∧ 0 < r ∧
    ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}

open Metric in
/-- A set has `C¹` graph boundary exactly when every frontier point has a ball in which the set is
the region above the graph of a `C¹` function with bounded derivative. -/
theorem hasC1GraphBoundary_iff {Ω : Set E} :
    Ω.HasC1GraphBoundary ↔ ∀ x ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (G : ℝ≥0) (r : ℝ),
      ‖ν‖ = 1 ∧ ContDiff ℝ 1 γ ∧ (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧
      (∀ z, ‖fderiv ℝ γ z‖ ≤ G) ∧ 0 < r ∧ ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ} :=
  Iff.rfl

open Metric in
/-- A set `Ω` has **`C^{1,1}` graph boundary** if near every point `x` of its frontier, in some
ball `B(x, r)`, it is the region `{z | γ z < ⟪z, ν⟫}` above the graph of a `C^{1,1}` function over
the hyperplane `ν^⊥`: `ν` is a unit vector and `γ` is a differentiable function invariant along
`ν` whose derivative is bounded by `G` and `M`-Lipschitz. -/
def HasC11GraphBoundary (Ω : Set E) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (G M : ℝ≥0) (r : ℝ), ‖ν‖ = 1 ∧ Differentiable ℝ γ ∧
    (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧ (∀ z, ‖fderiv ℝ γ z‖ ≤ G) ∧
    LipschitzWith M (fderiv ℝ γ) ∧ 0 < r ∧ ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}

open Metric in
/-- A set has `C^{1,1}` graph boundary exactly when every frontier point has a ball in which the
set is the region above the graph of a differentiable function with bounded, Lipschitz
derivative. -/
theorem hasC11GraphBoundary_iff {Ω : Set E} :
    Ω.HasC11GraphBoundary ↔ ∀ x ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (G M : ℝ≥0) (r : ℝ),
      ‖ν‖ = 1 ∧ Differentiable ℝ γ ∧ (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧
      (∀ z, ‖fderiv ℝ γ z‖ ≤ G) ∧ LipschitzWith M (fderiv ℝ γ) ∧ 0 < r ∧
      ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ} :=
  Iff.rfl

/-- A set with `C^{1,1}` graph boundary has `C¹` graph boundary: a differentiable height function
with Lipschitz, hence continuous, derivative is `C¹`. -/
theorem HasC11GraphBoundary.hasC1GraphBoundary {Ω : Set E} (h : Ω.HasC11GraphBoundary) :
    Ω.HasC1GraphBoundary := by
  refine hasC1GraphBoundary_iff.2 fun x hx => ?_
  obtain ⟨ν, γ, G, M, r, hν, hγ, hγν, hG, hM, hr, hΩr⟩ := hasC11GraphBoundary_iff.1 h x hx
  exact ⟨ν, γ, G, r, hν, contDiff_one_iff_fderiv.2 ⟨hγ, hM.continuous⟩, hγν, hG, hr, hΩr⟩

/-- A set with `C¹` graph boundary has Lipschitz graph boundary: near each frontier point it is
the region above the graph of a function with `‖Dγ‖ ≤ G`, which is `G`-Lipschitz. -/
theorem HasC1GraphBoundary.hasLipschitzGraphBoundary {Ω : Set E} (h : Ω.HasC1GraphBoundary) :
    Ω.HasLipschitzGraphBoundary := by
  refine hasLipschitzGraphBoundary_iff.2 fun x hx => ?_
  obtain ⟨ν, γ, G, r, hν, hγ, hγν, hG, hr, hpatch⟩ := hasC1GraphBoundary_iff.1 h x hx
  exact ⟨ν, γ, G, r, hν, lipschitzWith_of_nnNorm_fderiv_le (hγ.differentiable one_ne_zero)
    fun z => hG z, hγν, hr, hpatch⟩

/-- A set with `C^{1,1}` graph boundary has Lipschitz graph boundary, since it has `C¹` graph
boundary. -/
theorem HasC11GraphBoundary.hasLipschitzGraphBoundary {Ω : Set E} (h : Ω.HasC11GraphBoundary) :
    Ω.HasLipschitzGraphBoundary :=
  h.hasC1GraphBoundary.hasLipschitzGraphBoundary

open Metric in
/-- **One derivative bound for all boundary charts.** On a bounded set with `C¹` graph boundary in
a proper space, the height functions of the boundary charts can be chosen with one common bound `K`
on their derivatives: finitely many charts cover the compact frontier, and a chart at `y` on
`B(y, r)` is a chart at every frontier point of `B(y, r / 2)`, on the ball of radius `r / 2`. -/
theorem HasC1GraphBoundary.exists_forall_mem_frontier_norm_fderiv_le [ProperSpace E] {Ω : Set E}
    (hbdry : Ω.HasC1GraphBoundary) (hΩ : Bornology.IsBounded Ω) :
    ∃ K : ℝ≥0, ∀ x ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (r : ℝ), ‖ν‖ = 1 ∧ ContDiff ℝ 1 γ ∧
      (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧ (∀ z, ‖fderiv ℝ γ z‖ ≤ K) ∧ 0 < r ∧
      ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ} := by
  have hcpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose ν γ G r hν hγ hγν hG hr hpatch using hasC1GraphBoundary_iff.1 hbdry
  obtain ⟨t, ht⟩ := hcpt.elim_nhds_subcover' (fun x hx => ball x (r x hx / 2))
    fun x hx => ball_mem_nhds x (half_pos (hr x hx))
  refine ⟨t.sup fun y => G y y.property, fun x hx => ?_⟩
  obtain ⟨⟨y, hy⟩, hyt, hxy⟩ := mem_iUnion₂.1 (ht hx)
  have hsub : ball x (r y hy / 2) ⊆ ball y (r y hy) := fun z hz => by
    rw [mem_ball] at hz hxy ⊢
    linarith [dist_triangle z x y]
  refine ⟨ν y hy, γ y hy, r y hy / 2, hν y hy, hγ y hy, hγν y hy,
    fun z => (hG y hy z).trans (Finset.le_sup (f := fun y : frontier Ω => G y y.property) hyt),
    half_pos (hr y hy), ?_⟩
  rw [← inter_eq_left.2 hsub, inter_assoc, hpatch y hy, ← inter_assoc]

end Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E}

open Metric in
/-- **The uniform cone condition.** Let `Ω` be a bounded set in a proper real inner product space
with Lipschitz graph boundary (`Set.HasLipschitzGraphBoundary`). Then there are `0 < θ ≤ 1` and
`ε₀ > 0` such that for every `0 < ε ≤ ε₀`, every `x ∈ closure Ω` has a point `p` with
`dist x p ≤ ε` and every segment from `x` to a point of `closedBall p (θ ε)` inside
`closure Ω`. -/
theorem exists_forall_segment_subset_closure [ProperSpace E] (hΩ : Bornology.IsBounded Ω)
    (hbdry : Ω.HasLipschitzGraphBoundary) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x ∈ closure Ω,
      ∃ p, dist x p ≤ ε ∧ ∀ z ∈ closedBall p (θ * ε), segment ℝ x z ⊆ closure Ω := by
  have hcl : IsCompact (closure Ω) := hΩ.isCompact_closure
  choose! ν γ G r hν hγ hγν hr hpatch using hbdry
  -- Finitely many patch balls cover the compact frontier; with `interior Ω` they cover the
  -- closure, and a Lebesgue number `η` of this cover fixes the scale.
  obtain ⟨t, htfr, hcov⟩ :=
    (hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure).elim_nhds_subcover
      (fun x => ball x (r x)) fun x hx => ball_mem_nhds x (hr x hx)
  set c : Option t → Set E := fun i => i.elim (interior Ω) fun x => ball (x : E) (r x)
  have hcopen : ∀ i, IsOpen (c i) := by
    rintro (_ | x)
    · exact isOpen_interior
    · exact isOpen_ball
  have hccov : closure Ω ⊆ ⋃ i, c i := fun z hz => by
    by_cases hzi : z ∈ interior Ω
    · exact mem_iUnion.2 ⟨none, hzi⟩
    · obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hcov ⟨hz, hzi⟩)
      exact mem_iUnion.2 ⟨some ⟨x, hxt⟩, hzx⟩
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric hcl hcopen hccov
  -- The aperture `θ = 1 / (1 + ∑ G)` serves every patch of the finite cover.
  set S : ℝ := ∑ x ∈ t, (G x : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hθ1 : 1 / (1 + S) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨1 / (1 + S), by positivity, hθ1, η / 4, by positivity, fun ε hε hεη x hx => ?_⟩
  obtain ⟨i, hi⟩ := hleb x hx
  rcases i with _ | ⟨x₀, hx₀t⟩
  · -- Near the interior, the ball about `x` itself lies in `Ω`.
    refine ⟨x, by simp [hε.le], fun z hz => ?_⟩
    have hball : closedBall x (1 / (1 + S) * ε) ⊆ interior Ω :=
      (closedBall_subset_ball (by nlinarith [mul_le_of_le_one_left hε.le hθ1])).trans hi
    exact ((convex_closedBall x _).segment_subset (mem_closedBall_self (by positivity)) hz).trans
      (hball.trans (interior_subset.trans subset_closure))
  · -- In a patch, the cone opens along the normal `ν x₀`.
    have hx₀ : x₀ ∈ frontier Ω := htfr x₀ hx₀t
    have hG : (G x₀ : ℝ) ≤ S := Finset.single_le_sum (f := fun x => (G x : ℝ))
      (fun _ _ => NNReal.coe_nonneg _) hx₀t
    refine exists_forall_segment_subset_closure_of_ball_subset (hν x₀ hx₀) (hγ x₀ hx₀)
      (hγν x₀ hx₀) (hpatch x₀ hx₀) hx hi hε (by linarith) ?_
    rw [mul_one_div, div_le_one (by positivity)]
    linarith

end TauCeti
