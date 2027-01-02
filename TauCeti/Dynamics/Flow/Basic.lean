/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Invariant sets and basic flow lemmas

This file supplements Mathlib's `IsInvariant` predicate and `Flow` API from
`Mathlib.Dynamics.Flow`.

## Main declarations

* `IsInvariant.apply_mem_iff`: if some map of the family sends `ϕ g x` back to `x`, then `ϕ g x`
  lies in an invariant subset exactly when `x` does.
* `Flow.apply_comm`: the maps of a flow by a commutative time monoid commute.
* `Flow.map_neg_apply_map`, `Flow.map_apply_map_neg`: the time-`(-t)` map undoes the time-`t` map
  and conversely.
* `Flow.apply_mem_of_le_of_apply_mem`: a trajectory in a backward-invariant set at a given time
  lies in that set at every earlier time.
* `Flow.apply_eq_self_of_forall_pos`: a point fixed at every positive time is fixed at every time.
* `Flow.orbit_apply`: flowing a point does not change its orbit.
* `Flow.orbit_eq_iff`: two points have the same orbit exactly when one lies on the orbit of the
  other.
* `Flow.orbit_union_orbit_eq`: two points on different orbits inside the union of two orbits
  have these two orbits.
* `Flow.orbit_reverse`: reversing time does not change the orbits.
* `Flow.prod`: the product of two flows with the same time.
* `Flow.continuous_eval_const`: the flow line `t ↦ ϕ t x` through a point is continuous.
* `Flow.eq_id_of_discreteTopology`: a flow on a discrete space by a preconnected time is the
  identity.
* `Flow.tendstoUniformly_nhds`: on a compact uniform space, the time-`r` maps converge uniformly
  to the time-`s` map as `r → s`.
* `Flow.exists_mem_uniformity_forall_mem_flow_mem_of_isCompact_of_isCompact`: uniform
  equicontinuity, at the points of a compact set, of the time-`u` maps for `u` in a compact set of
  times.
* `Flow.exists_mem_uniformity_forall_mem_flow_mem_of_isCompact`: the same at all points of a
  compact space.
* `Flow.exists_pos_forall_abs_le_dist_apply_le`: on a compact pseudometric space, a flow of `ℝ`
  moves no point far in a short time.
* `Flow.exists_nhds_isOpen_mapsTo`: near any time, a fixed nonempty open set flows into a given
  nonempty open set.
* `Flow.continuousVAdd`: the action `ϕ.toAddAction` of a flow is jointly continuous.
* `Flow.map_nsmul`: the time-`(k • t)` map is the `k`-th iterate of the time-`t` map.
* `Flow.exists_apply_eq_apply_iterate`: for `0 < T`, the time-`t` map with `t ≥ N • T` is a
  time-`s` map, `0 ≤ s < T`, after at least `N` iterates of the time-`T` map.
* `Flow.nsmul_apply_eq_self`: a point fixed at time `L` is fixed at every multiple of `L`.
* `Flow.frequently_apply_eq_self_of_apply_eq_self`: if a point returns to itself at a positive time
  of a directed Archimedean ordered time monoid, it does so at arbitrarily late times.
* `Flow.orbit_eq_of_apply_eq_self`: if a point returns to itself at a positive time of an
  Archimedean ordered time monoid, every point of its orbit has the same orbit. For a semiflow the
  orbit is the forward orbit.
* `Flow.exists_mem_Ico_apply_eq_of_apply_eq_self`: if a point returns to itself at a time `L > 0`,
  every time can be reduced to one in `[0, L)` without changing the point of the orbit.
* `Flow.exists_mem_Ico_apply_eq_of_apply_eq_self_of_lt`: if a point returns to itself at two times
  `a < b`, every time can be reduced to one in `[a, b)` in the same sense.
* `Flow.apply_eq_self_of_forall_le`: a point fixed at all small nonnegative times is fixed at every
  time.
* `Flow.coe_toHomeomorph`, `Flow.coe_toHomeomorph_symm`: the homeomorphism `ϕ.toHomeomorph t` is
  the time-`t` map, with inverse the time-`(-t)` map.
* `Flow.toHomeomorph_zpow`: the `k`-th power of `ϕ.toHomeomorph t` is `ϕ.toHomeomorph (k • t)`.
* `Flow.timeChange`: the time change `t ↦ ϕ (c * t)` of a flow by a factor `c`.
* `Flow.timeChange_one`, `Flow.timeChange_timeChange`: the time change by `1` is the flow, and time
  changes compose by multiplying the factors.
* `Flow.reverse_reverse`: reversing a flow twice gives it back.
* `Flow.reverse_eq_timeChange_neg_one`: the reversed flow is the time change by `-1`.
* `Flow.reverse_timeChange`, `Flow.timeChange_neg`: reversing a time change by `c` is the time
  change by `c` of the reversed flow, and the time change by `-c` is that of the reversed flow
  by `c`.
* `IsInvariant.flow_reverse`, `IsInvariant.flow_timeChange`: a set invariant under a flow is
  invariant under its reversal and under its time changes.
* `Flow.isInvariant_reverse_iff`: a set is invariant under the reversed flow exactly when it is
  invariant under the flow.
* `Flow.exists_forall_exists_mem_Ioo_apply_mem`: if the forward orbits of the points of a compact
  set all meet an open set at positive times, they all meet it at positive times before a common
  time.
* `Flow.exists_mapsTo_neg_interior_of_isCompact`: if the interior of a backward-invariant set
  meets every orbit through a compact set, one nonpositive time map carries the compact set into it.
* `Flow.exists_apply_mem_of_add_le_of_isCompact`: under the same hypotheses, a trajectory in the
  compact set sufficiently long after time `s` is in the backward-invariant set at time `s`.
* `Flow.tendsto_abs_atTop_of_forall_apply_ne`: in a Hausdorff space, times between points converging
  to two points that no time joins tend to infinity in absolute value.
* `Flow.tendsto_apply_add_of_tendsto`, `Flow.tendsto_apply_of_tendsto_sub`: if `ϕ (a n) (x n)`
  converges, so do the points at the times `e + a n`, and at times whose differences with `a n`
  converge.
* `Flow.homotopic_of_eq_apply`: two maps into an embedded space that send `y` to the flow line of
  `p y` at the times `τ₀ y` and `τ₁ y`, for continuous `p`, `τ₀` and `τ₁`, are homotopic if the flow
  lines stay in the embedded space at the times in between.
* `Flow.homotopic_id`: each time map of a flow of `ℝ` is homotopic to the identity.
* `Flow.homotopic_id_restrict`: on a forward invariant set, each forward time map is homotopic to
  the identity.
-/

public section

/-- Let `s` be invariant under a family of maps `ϕ`. If a map `ϕ g'` of the family sends `ϕ g x`
back to `x`, then `ϕ g x` lies in `s` exactly when `x` does. -/
theorem IsInvariant.apply_mem_iff {G X : Type*} {ϕ : G → X → X} {s : Set X}
    (hs : IsInvariant ϕ s) {g g' : G} {x : X} (h : ϕ g' (ϕ g x) = x) :
    ϕ g x ∈ s ↔ x ∈ s :=
  ⟨fun hx ↦ h ▸ hs g' hx, fun hx ↦ hs g hx⟩

namespace Flow

variable {τ α : Type*} [TopologicalSpace τ] [TopologicalSpace α]

/-- The maps of a flow by a commutative time monoid commute. -/
theorem apply_comm [AddCommMonoid τ] (ϕ : Flow τ α) (s t : τ) (x : α) :
    ϕ s (ϕ t x) = ϕ t (ϕ s x) := by
  rw [← map_add, add_comm, map_add]

/-- The time-`(-t)` map undoes the time-`t` map. -/
@[simp]
theorem map_neg_apply_map [AddGroup τ] (ϕ : Flow τ α) (t : τ) (x : α) : ϕ (-t) (ϕ t x) = x := by
  rw [← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply]

/-- The time-`t` map undoes the time-`(-t)` map. -/
@[simp]
theorem map_apply_map_neg [AddGroup τ] (ϕ : Flow τ α) (t : τ) (x : α) : ϕ t (ϕ (-t) x) = x := by
  rw [← ϕ.map_add, add_neg_cancel, ϕ.map_zero_apply]

/-- If `W` is invariant under the backward flow, a trajectory in `W` at time `t` is in `W` at
any earlier time `s`. -/
theorem apply_mem_of_le_of_apply_mem [AddGroup τ] [Preorder τ] [AddRightMono τ]
    (ϕ : Flow τ α) {W : Set α} (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W)
    {s t : τ} (hst : s ≤ t) {x : α} (hx : ϕ t x ∈ W) : ϕ s x ∈ W := by
  have h := hW (sub_nonneg.mpr hst) hx
  dsimp only at h
  rwa [← ϕ.map_add, neg_sub, sub_add_cancel] at h

/-- A point fixed by the flow at every positive time is fixed at every time. -/
theorem apply_eq_self_of_forall_pos [AddCommGroup τ] [LinearOrder τ] [IsOrderedAddMonoid τ]
    {ϕ : Flow τ α} {x : α} (h : ∀ t, 0 < t → ϕ t x = x) (t : τ) : ϕ t x = x := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · conv_lhs => rw [← h (-t) (neg_pos.2 ht)]
    exact map_apply_map_neg ϕ t x
  · exact map_zero_apply ϕ x
  · exact h t ht

/-- All points of an orbit have the same orbit. -/
@[simp]
theorem orbit_apply [AddGroup τ] (ϕ : Flow τ α) (s : τ) (x : α) : orbit ϕ (ϕ s x) = orbit ϕ x :=
  @AddAction.orbit_vadd τ α _ ϕ.toAddAction s x

/-- Two points have the same orbit exactly when the first lies on the orbit of the second. This is
`AddAction.orbit_eq_iff` for the action of the flow. -/
theorem orbit_eq_iff [AddGroup τ] (ϕ : Flow τ α) {x y : α} :
    orbit ϕ x = orbit ϕ y ↔ x ∈ orbit ϕ y :=
  @AddAction.orbit_eq_iff τ α _ ϕ.toAddAction x y

/-- Two points on different orbits, both in the union of the orbits of `u₁` and `u₂`, have these
two orbits. -/
theorem orbit_union_orbit_eq [AddGroup τ] (ϕ : Flow τ α) {u₁ u₂ y₁ y₂ : α}
    (h₁ : y₁ ∈ ϕ.orbit u₁ ∪ ϕ.orbit u₂) (h₂ : y₂ ∈ ϕ.orbit u₁ ∪ ϕ.orbit u₂)
    (hne : y₂ ∉ ϕ.orbit y₁) : ϕ.orbit y₁ ∪ ϕ.orbit y₂ = ϕ.orbit u₁ ∪ ϕ.orbit u₂ := by
  have key {y : α} (h : y ∈ ϕ.orbit u₁ ∪ ϕ.orbit u₂) :
      ϕ.orbit y = ϕ.orbit u₁ ∨ ϕ.orbit y = ϕ.orbit u₂ :=
    h.imp (ϕ.orbit_eq_iff).2 (ϕ.orbit_eq_iff).2
  have hne' : ϕ.orbit y₂ ≠ ϕ.orbit y₁ := fun h ↦ hne ((ϕ.orbit_eq_iff).1 h)
  rcases key h₁ with e₁ | e₁ <;> rcases key h₂ with e₂ | e₂
  · exact (hne' (e₂.trans e₁.symm)).elim
  · rw [e₁, e₂]
  · rw [e₁, e₂, Set.union_comm]
  · exact (hne' (e₂.trans e₁.symm)).elim

/-- Reversing time does not change the orbits of a flow. -/
@[simp]
theorem orbit_reverse [SubtractionCommMonoid τ] [ContinuousNeg τ] (ϕ : Flow τ α) (x : α) :
    ϕ.reverse.orbit x = ϕ.orbit x := by
  ext y
  simp only [Flow.mem_orbit_iff, Flow.reverse_apply]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by rwa [neg_neg]⟩⟩

/-- The **product of two flows** with the same time: `(ϕ.prod ψ) t (x, y) = (ϕ t x, ψ t y)`. -/
def prod {β : Type*} [TopologicalSpace β] [AddZero τ] (ϕ : Flow τ α) (ψ : Flow τ β) :
    Flow τ (α × β) where
  toFun t p := (ϕ t p.1, ψ t p.2)
  cont' := by fun_prop
  map_add' t₁ t₂ p := by
    simp only [ϕ.map_add, ψ.map_add]
  map_zero' p := by
    simp only [ϕ.map_zero_apply, ψ.map_zero_apply]

/-- A product of flows acts on each component by the corresponding flow. -/
@[simp]
theorem prod_apply {β : Type*} [TopologicalSpace β] [AddZero τ] (ϕ : Flow τ α) (ψ : Flow τ β)
    (t : τ) (p : α × β) : ϕ.prod ψ t p = (ϕ t p.1, ψ t p.2) :=
  (rfl)

/-- The flow line `t ↦ ϕ t x` through a point `x` is continuous. -/
theorem continuous_eval_const [AddZero τ] (ϕ : Flow τ α) (x : α) : Continuous fun t ↦ ϕ t x :=
  ϕ.continuous continuous_id continuous_const

/-- **A flow on a discrete space is the identity** when time is preconnected: each flow line
`t ↦ ϕ t x` is a continuous map from a preconnected space to a discrete one, hence constant, and it
passes through `x` at time `0`. -/
theorem eq_id_of_discreteTopology [AddZero τ] [PreconnectedSpace τ] [DiscreteTopology α]
    (ϕ : Flow τ α) : ϕ = Flow.id τ α :=
  ext fun t x ↦
    ((ϕ.continuous_eval_const x).isConst_of_preconnectedSpace t 0).trans (ϕ.map_zero_apply x)

open scoped Topology in
/-- On a compact uniform space, the time-`r` maps of a flow converge uniformly to the time-`s`
map as `r → s`. -/
theorem tendstoUniformly_nhds {X : Type*} [UniformSpace X] [CompactSpace X] [AddZero τ]
    (ϕ : Flow τ X) (s : τ) : TendstoUniformly (fun r ↦ ϕ r) (ϕ s) (𝓝 s) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.1
    ((ContinuousMap.curry ⟨_, ϕ.cont'⟩).continuous.tendsto s)

open scoped Uniformity in
/-- The time-`u` maps of a flow for `u` in a compact set `K` of times are uniformly equicontinuous
at the points of a compact set `L`: every entourage `U` has an entourage `V` such that the pairs
`(x, y) ∈ V` with `x ∈ L` stay in `U` under all of them. The point `y` need not lie in `L`. -/
theorem exists_mem_uniformity_forall_mem_flow_mem_of_isCompact_of_isCompact {X : Type*}
    [UniformSpace X] [AddZero τ] (ϕ : Flow τ X) {K : Set τ} (hK : IsCompact K) {L : Set X}
    (hL : IsCompact L) {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    ∃ V ∈ 𝓤 X, ∀ x ∈ L, ∀ y, (x, y) ∈ V → ∀ u ∈ K, (ϕ u x, ϕ u y) ∈ U := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- The map sending `x` to its flow line on `K` is continuous for the uniform convergence on `K`,
  -- hence uniformly continuous at the points of the compact set `L`.
  let F : C(X, C(K, X)) := ContinuousMap.curry
    ⟨fun p : X × K ↦ ϕ p.2 p.1, ϕ.continuous (continuous_subtypeVal.comp continuous_snd)
      continuous_fst⟩
  exact ⟨_, hL.uniformContinuousAt_of_continuousAt F (fun _ _ ↦ F.continuous.continuousAt)
    (ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact.mem_of_mem hU),
    fun x hx y hxy u hu ↦ hxy hx ⟨u, hu⟩⟩

open scoped Uniformity in
/-- On a compact uniform space, the time-`u` maps of a flow for `u` in a compact set `K` of times
are uniformly equicontinuous: every entourage `U` has an entourage `V` whose pairs stay in `U` under
all of them. -/
theorem exists_mem_uniformity_forall_mem_flow_mem_of_isCompact {X : Type*} [UniformSpace X]
    [CompactSpace X] [AddZero τ] (ϕ : Flow τ X) {K : Set τ} (hK : IsCompact K) {U : SetRel X X}
    (hU : U ∈ 𝓤 X) : ∃ V ∈ 𝓤 X, ∀ x y, (x, y) ∈ V → ∀ u ∈ K, (ϕ u x, ϕ u y) ∈ U := by
  simpa only [Set.mem_univ, true_imp_iff] using
    ϕ.exists_mem_uniformity_forall_mem_flow_mem_of_isCompact_of_isCompact hK isCompact_univ hU

/-- On a compact pseudometric space a flow of `ℝ` moves no point far in a short time. -/
theorem exists_pos_forall_abs_le_dist_apply_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (g : Flow ℝ X) {η : ℝ} (hη : 0 < η) :
    ∃ τ > (0 : ℝ), ∀ u : ℝ, |u| ≤ τ → ∀ a, dist (g u a) a ≤ η := by
  obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendstoUniformly_iff.1 (g.tendstoUniformly_nhds 0) η hη)
  refine ⟨τ / 2, half_pos hτ, fun u hu a ↦ ?_⟩
  have := hball (y := u) (by rw [Real.dist_eq, sub_zero]; linarith) a
  rw [g.map_zero_apply, dist_comm] at this
  exact this.le

open scoped Topology in
/-- **Flowing an open set into `V` near a time `r`.** For a point `v` of an open set `V` and a time
`r`, there are a neighbourhood `I` of `r` and a nonempty open set `W` that the time-`s` map sends
into `V` for every `s ∈ I`. -/
theorem exists_nhds_isOpen_mapsTo [AddGroup τ] (ϕ : Flow τ α) {V : Set α} (hV : IsOpen V) {v : α}
    (hv : v ∈ V) (r : τ) :
    ∃ I ∈ 𝓝 r, ∃ W : Set α, IsOpen W ∧ W.Nonempty ∧ ∀ s ∈ I, Set.MapsTo (ϕ s) W V := by
  have hc : ContinuousAt (fun p : τ × α ↦ ϕ p.1 p.2) (r, ϕ (-r) v) :=
    (ϕ.continuous continuous_fst continuous_snd).continuousAt
  have hmem : (fun p : τ × α ↦ ϕ p.1 p.2) ⁻¹' V ∈ 𝓝 (r, ϕ (-r) v) :=
    hc.preimage_mem_nhds (hV.mem_nhds (by rwa [map_apply_map_neg]))
  obtain ⟨I, hI, W, hW, hIW⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨W', hW'W, hW'o, hW'mem⟩ := mem_nhds_iff.1 hW
  exact ⟨I, hI, W', hW'o, ⟨_, hW'mem⟩, fun s hs w hw ↦ hIW (Set.mk_mem_prod hs (hW'W hw))⟩

/-- The action `ϕ.toAddAction` of a flow is jointly continuous, since `t +ᵥ x` is `ϕ t x` by
definition of `Flow.toAddAction`. -/
theorem continuousVAdd [AddMonoid τ] (ϕ : Flow τ α) :
    @ContinuousVAdd τ α ϕ.toAddAction.toVAdd _ _ :=
  letI := ϕ.toAddAction
  ⟨ϕ.cont'⟩

/-- The time-`(k • t)` map of a flow is the `k`-th iterate of its time-`t` map. -/
theorem map_nsmul [AddMonoid τ] (ϕ : Flow τ α) (k : ℕ) (t : τ) : ϕ (k • t) = (ϕ t)^[k] := by
  induction k with
  | zero => simp [ϕ.map_zero]
  | succ k ih =>
    funext x
    rw [succ_nsmul', ϕ.map_add, ih, Function.iterate_succ_apply']

/-- **Division of a time by a period.** For `0 < T` and `N • T ≤ t`, write `t = n • T + s` with
`n ≥ N` and `0 ≤ s < T`. Then the time-`t` map of a flow is `n` iterates of the time-`T` map
followed by the time-`s` map. -/
theorem exists_apply_eq_apply_iterate [AddCommGroup τ] [LinearOrder τ] [IsOrderedAddMonoid τ]
    [Archimedean τ] (ϕ : Flow τ α) {T t : τ} (hT : 0 < T) {N : ℕ} (hN : N • T ≤ t) :
    ∃ n ≥ N, ∃ s ∈ Set.Ico 0 T, n • T + s = t ∧ ∀ x, ϕ t x = ϕ s ((ϕ T)^[n] x) := by
  obtain ⟨k, ⟨hk, hk'⟩, -⟩ := existsUnique_zsmul_near_of_pos hT (t - N • T)
  have hk₀ : 0 ≤ k := Int.lt_add_one_iff.1 <|
    (zsmul_lt_zsmul_iff_left hT).1 ((zero_zsmul T).trans_le (sub_nonneg.2 hN) |>.trans_lt hk')
  lift k to ℕ using hk₀
  rw [add_zsmul, one_zsmul, natCast_zsmul] at hk'
  rw [natCast_zsmul] at hk
  have hs : (N + k) • T + (t - N • T - k • T) = t := by rw [add_nsmul]; abel
  refine ⟨N + k, Nat.le_add_right N k, t - N • T - k • T,
    ⟨sub_nonneg.2 hk, sub_lt_iff_lt_add'.2 hk'⟩, hs, fun x ↦ ?_⟩
  rw [← ϕ.map_nsmul, ← ϕ.map_add, add_comm, hs]

/-- A point fixed at time `L` is fixed at every multiple of `L`. -/
theorem nsmul_apply_eq_self [AddMonoid τ] {ϕ : Flow τ α} {x : α} {L : τ} (hx : ϕ L x = x) (n : ℕ) :
    ϕ (n • L) x = x := by
  rw [map_nsmul]
  exact Function.IsFixedPt.iterate hx n

/-- A point that returns to itself at a positive time returns to itself at arbitrarily late times,
for a directed Archimedean ordered time monoid. -/
theorem frequently_apply_eq_self_of_apply_eq_self [AddCommMonoid τ] [PartialOrder τ]
    [IsDirectedOrder τ] [Archimedean τ] {ϕ : Flow τ α} {x : α} {L : τ} (hL : 0 < L)
    (hx : ϕ L x = x) : ∃ᶠ t in Filter.atTop, ϕ t x = x :=
  Filter.frequently_atTop.2 fun s ↦
    let ⟨n, hn⟩ := Archimedean.arch s hL
    ⟨n • L, hn, nsmul_apply_eq_self hx n⟩

/-- If `ϕ L x = x` for a positive time `L`, every point of the orbit of `x` has the same orbit as
`x`. The times form an Archimedean ordered monoid; for a semiflow, whose times are the nonnegative
reals, the orbit is the forward orbit. -/
theorem orbit_eq_of_apply_eq_self [AddCommMonoid τ] [PartialOrder τ] [Archimedean τ]
    [ExistsAddOfLE τ] {ϕ : Flow τ α} {x y : α} {L : τ} (hL : 0 < L) (hx : ϕ L x = x)
    (hy : y ∈ orbit ϕ x) : orbit ϕ y = orbit ϕ x := by
  obtain ⟨s, rfl⟩ := ϕ.mem_orbit_iff.1 hy
  -- A multiple of `L` exceeds `s`, so `x` is on the orbit of `ϕ s x`.
  obtain ⟨n, hn⟩ := Archimedean.arch s hL
  obtain ⟨r, hr⟩ := exists_add_of_le hn
  have hrx : ϕ r (ϕ s x) = x := by
    rw [← map_add, add_comm, ← hr, nsmul_apply_eq_self hx]
  refine Set.Subset.antisymm ?_ ?_ <;> rintro z hz <;> obtain ⟨t, rfl⟩ := ϕ.mem_orbit_iff.1 hz
  · exact ϕ.mem_orbit_iff.2 ⟨t + s, map_add _ _ _ _⟩
  · exact ϕ.mem_orbit_iff.2 ⟨t + r, by rw [map_add, hrx]⟩

section LinearOrder

variable [AddCommMonoid τ] [LinearOrder τ] [IsOrderedAddMonoid τ] [Archimedean τ] [ExistsAddOfLE τ]
  {ϕ : Flow τ α} {x : α}

/-- If `ϕ L x = x` for a positive time `L`, every point of the orbit of `x` is `ϕ r x` for some
time `r ∈ [0, L)`. -/
theorem exists_mem_Ico_apply_eq_of_apply_eq_self {L : τ} (hL : 0 < L) (hx : ϕ L x = x) (t : τ) :
    ∃ r ∈ Set.Ico 0 L, ϕ t x = ϕ r x := by
  wlog ht : 0 ≤ t generalizing t
  · -- Adding a multiple of `L` makes a negative time nonnegative.
    obtain ⟨s, hs⟩ := exists_add_of_le (le_of_not_ge ht)
    obtain ⟨n, hn⟩ := Archimedean.arch s hL
    obtain ⟨r, hr, h⟩ := this (t + n • L) (hs.trans_le (by gcongr))
    exact ⟨r, hr, by rwa [map_add, nsmul_apply_eq_self hx] at h⟩
  -- Let `n` be the least number with `t ≤ n • L`.
  classical
  have hex := Archimedean.arch t hL
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, t ≤ n • L ∧ ∀ m < n, ¬ t ≤ m • L :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ ↦ Nat.find_min hex⟩
  -- If `t` is this multiple of `L`, then `ϕ t x = x`; otherwise subtract `(n - 1) • L`.
  rcases hn.eq_or_lt with rfl | hlt
  · exact ⟨0, ⟨le_rfl, hL⟩, by rw [nsmul_apply_eq_self hx, map_zero_apply]⟩
  cases n with
  | zero => exact absurd ht (by simpa using hlt)
  | succ m =>
    have hm : m • L < t := not_le.1 (hmin m m.lt_succ_self)
    obtain ⟨r, rfl⟩ := exists_add_of_le hm.le
    refine ⟨r, ⟨le_of_not_gt fun hr ↦ ?_, lt_of_not_ge fun hr ↦ ?_⟩, ?_⟩
    · exact hm.not_ge (add_le_of_nonpos_right hr.le)
    · exact hlt.not_ge (by rw [succ_nsmul]; gcongr)
    · rw [add_comm, map_add, nsmul_apply_eq_self hx]

/-- If `ϕ a x = x` and `ϕ b x = x` for two times `a < b`, every point of the orbit of `x` is
`ϕ r x` for some time `r ∈ [a, b)`. -/
theorem exists_mem_Ico_apply_eq_of_apply_eq_self_of_lt {a b : τ} (hab : a < b) (ha : ϕ a x = x)
    (hb : ϕ b x = x) (t : τ) : ∃ r ∈ Set.Ico a b, ϕ t x = ϕ r x := by
  obtain ⟨L, rfl⟩ := exists_add_of_le hab.le
  have hL : ϕ L x = x := by rwa [add_comm, map_add, ha] at hb
  obtain ⟨r, hr, htr⟩ := exists_mem_Ico_apply_eq_of_apply_eq_self (pos_of_lt_add_right hab) hL t
  have har : ϕ (a + r) x = ϕ r x := by rw [add_comm, map_add, ha]
  have hle : a + r ≤ a + L := by gcongr; exact hr.2.le
  -- Addition need not be strictly monotone: if `a + r = a + L`, the time `a` takes its place.
  rcases hle.eq_or_lt with h | h
  · exact ⟨a, ⟨le_rfl, hab⟩, by rw [htr, ← har, h, hb, ha]⟩
  · exact ⟨a + r, ⟨le_add_of_nonneg_right hr.1, h⟩, htr.trans har.symm⟩

/-- A point fixed by a flow at all times in an interval `[0, δ]` with `δ > 0` is fixed at every
time. -/
theorem apply_eq_self_of_forall_le {δ : τ} (hδ : 0 < δ) (h : ∀ r, 0 ≤ r → r ≤ δ → ϕ r x = x)
    (t : τ) : ϕ t x = x := by
  obtain ⟨r, hr, ht⟩ := exists_mem_Ico_apply_eq_of_apply_eq_self hδ (h δ hδ.le le_rfl) t
  rw [ht, h r hr.1 hr.2.le]

end LinearOrder

/-- The homeomorphism `ϕ.toHomeomorph t` is the time-`t` map. -/
@[simp]
theorem coe_toHomeomorph [AddGroup τ] (ϕ : Flow τ α) (t : τ) : ⇑(ϕ.toHomeomorph t) = ϕ t :=
  (rfl)

/-- The inverse of the homeomorphism `ϕ.toHomeomorph t` is the time-`(-t)` map. -/
@[simp]
theorem coe_toHomeomorph_symm [AddGroup τ] (ϕ : Flow τ α) (t : τ) :
    ⇑(ϕ.toHomeomorph t).symm = ϕ (-t) :=
  (rfl)

/-- The integer powers of the homeomorphism `ϕ.toHomeomorph t` are the homeomorphisms at the integer
multiples of `t`. -/
@[simp]
theorem toHomeomorph_zpow [AddGroup τ] (ϕ : Flow τ α) (t : τ) (k : ℤ) :
    ϕ.toHomeomorph t ^ k = ϕ.toHomeomorph (k • t) := by
  induction k with
  | zero => ext; simp
  | succ k ih => ext; simp [zpow_add_one, ih, add_zsmul, map_add]
  | pred k ih =>
    rw [zpow_sub_one, ih, sub_zsmul, one_zsmul]
    ext
    simp [map_add]

/-- The **time change** of a flow by a factor `c`: the flow `t ↦ ϕ (c * t)`. -/
def timeChange [NonUnitalNonAssocSemiring τ] [ContinuousMul τ] (ϕ : Flow τ α) (c : τ) :
    Flow τ α where
  toFun t := ϕ (c * t)
  cont' := ϕ.continuous (continuous_const.mul continuous_fst) continuous_snd
  map_add' t s x := by rw [mul_add, ϕ.map_add]
  map_zero' x := by rw [mul_zero, ϕ.map_zero_apply]

/-- The time-`t` map of the time change by `c` is the time-`(c * t)` map. -/
@[simp]
theorem timeChange_apply [NonUnitalNonAssocSemiring τ] [ContinuousMul τ] (ϕ : Flow τ α)
    (c t : τ) : ϕ.timeChange c t = ϕ (c * t) :=
  (rfl)

/-- The time change by `1` of a flow is the flow. -/
@[simp]
theorem timeChange_one [NonAssocSemiring τ] [ContinuousMul τ] (ϕ : Flow τ α) :
    ϕ.timeChange 1 = ϕ :=
  Flow.ext fun t x ↦ by rw [timeChange_apply, one_mul]

/-- The time change by `b` of the time change by `a` is the time change by `a * b`. -/
@[simp]
theorem timeChange_timeChange [NonUnitalSemiring τ] [ContinuousMul τ] (ϕ : Flow τ α) (a b : τ) :
    (ϕ.timeChange a).timeChange b = ϕ.timeChange (a * b) :=
  Flow.ext fun t x ↦ by rw [timeChange_apply, timeChange_apply, timeChange_apply, mul_assoc]

/-- The time-`t` map of the reversed flow is the time-`(-t)` map. -/
@[simp]
theorem coe_reverse_apply [SubtractionCommMonoid τ] [ContinuousNeg τ] (ϕ : Flow τ α) (t : τ) :
    ϕ.reverse t = ϕ (-t) :=
  (rfl)

/-- The reversed flow, as a function of time, is `t ↦ ϕ (-t)`. Unlike `coe_reverse_apply`, this
rewrites the coerced flow as a whole, so `rw` can use it under a binder over the time. -/
theorem coe_reverse [SubtractionCommMonoid τ] [ContinuousNeg τ] (ϕ : Flow τ α) :
    ⇑ϕ.reverse = fun t ↦ ϕ (-t) :=
  funext ϕ.coe_reverse_apply

/-- Reversing a flow twice gives it back. -/
@[simp]
theorem reverse_reverse [SubtractionCommMonoid τ] [ContinuousNeg τ] (ϕ : Flow τ α) :
    ϕ.reverse.reverse = ϕ :=
  Flow.ext fun t x ↦ by rw [reverse_apply, reverse_apply, neg_neg]

/-- The reversed flow is the time change by `-1`. -/
theorem reverse_eq_timeChange_neg_one [Ring τ] [IsTopologicalRing τ] (ϕ : Flow τ α) :
    ϕ.reverse = ϕ.timeChange (-1) :=
  Flow.ext fun t x ↦ by rw [reverse_apply, timeChange_apply, neg_one_mul]

/-- Reversing the time change by `c` of a flow gives the time change by `c` of the reversed flow. -/
theorem reverse_timeChange [NonUnitalNonAssocRing τ] [IsTopologicalRing τ] (ϕ : Flow τ α)
    (c : τ) : (ϕ.timeChange c).reverse = ϕ.reverse.timeChange c :=
  Flow.ext fun t x ↦ by rw [reverse_apply, timeChange_apply, timeChange_apply, reverse_apply,
    mul_neg]

/-- The time change by `-c` of a flow is the time change by `c` of the reversed flow. -/
theorem timeChange_neg [NonUnitalNonAssocRing τ] [IsTopologicalRing τ] (ϕ : Flow τ α) (c : τ) :
    ϕ.timeChange (-c) = ϕ.reverse.timeChange c :=
  Flow.ext fun t x ↦ by rw [timeChange_apply, timeChange_apply, reverse_apply, neg_mul]

/-- A set invariant under a flow is invariant under the reversed flow. -/
theorem _root_.IsInvariant.flow_reverse [SubtractionCommMonoid τ] [ContinuousNeg τ]
    {ϕ : Flow τ α} {s : Set α} (h : IsInvariant ϕ s) : IsInvariant ϕ.reverse s :=
  fun t ↦ by rw [coe_reverse_apply]; exact h (-t)

/-- A set is invariant under the reversed flow if and only if it is invariant under the flow. -/
@[simp]
theorem isInvariant_reverse_iff [SubtractionCommMonoid τ] [ContinuousNeg τ] {ϕ : Flow τ α}
    {s : Set α} : IsInvariant ϕ.reverse s ↔ IsInvariant ϕ s :=
  ⟨fun h ↦ ϕ.reverse_reverse ▸ h.flow_reverse, IsInvariant.flow_reverse⟩

/-- A set invariant under a flow is invariant under every time change of it. -/
theorem _root_.IsInvariant.flow_timeChange [NonUnitalNonAssocSemiring τ] [ContinuousMul τ]
    {ϕ : Flow τ α} {s : Set α} (h : IsInvariant ϕ s) (c : τ) : IsInvariant (ϕ.timeChange c) s :=
  fun t ↦ by rw [timeChange_apply]; exact h (c * t)

/-- **A uniform time to reach an open set.** If the forward orbit of every point of a compact set
`C` meets an open set `W` at some positive time, then there is one time `T` such that each of these
orbits meets `W` at some time in `(0, T)`. -/
theorem exists_forall_exists_mem_Ioo_apply_mem [AddZero τ] [Preorder τ] [IsDirectedOrder τ]
    [NoMaxOrder τ] (ϕ : Flow τ α) {C W : Set α} (hC : IsCompact C) (hW : IsOpen W)
    (h : ∀ x ∈ C, ∃ t > 0, ϕ t x ∈ W) : ∃ T, ∀ x ∈ C, ∃ σ ∈ Set.Ioo 0 T, ϕ σ x ∈ W := by
  have hU : ∀ T : τ, IsOpen {x | ∃ σ ∈ Set.Ioo 0 T, ϕ σ x ∈ W} := fun T ↦ by
    have hset : {x | ∃ σ ∈ Set.Ioo 0 T, ϕ σ x ∈ W} = ⋃ σ ∈ Set.Ioo 0 T, ϕ σ ⁻¹' W := by
      ext
      simp
    rw [hset]
    exact isOpen_biUnion fun σ _ ↦ hW.preimage (ϕ.continuous_toFun σ)
  refine hC.elim_directed_cover _ hU (fun x hx ↦ ?_)
    (Monotone.directed_le fun T T' hT x ⟨σ, hσ, hσW⟩ ↦ ⟨σ, ⟨hσ.1, hσ.2.trans_le hT⟩, hσW⟩)
  obtain ⟨σ, hσ, hσW⟩ := h x hx
  obtain ⟨T, hT⟩ := exists_gt σ
  exact Set.mem_iUnion.2 ⟨T, σ, ⟨hσ, hT⟩, hσW⟩

/-- If `W` is backward-invariant and its interior meets every orbit through a compact set `K`,
then `K` is carried into `interior W` by a single nonpositive time map. -/
theorem exists_mapsTo_neg_interior_of_isCompact [AddGroup τ] [Preorder τ] [AddLeftMono τ]
    [IsDirectedOrder τ] (ϕ : Flow τ α) {W : Set α} (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W)
    {K : Set α} (hcover : ∀ x ∈ K, ∃ t : τ, ϕ (-t) x ∈ interior W) (hK : IsCompact K) :
    ∃ t : τ, 0 ≤ t ∧ Set.MapsTo (ϕ (-t)) K (interior W) := by
  let U : τ → Set α := fun t ↦ ϕ (-t) ⁻¹' interior W
  have hmono : Monotone U := by
    intro a b hab x hx
    have hback : IsForwardInvariant (fun t ↦ ϕ (-t)) (interior W) :=
      fun t ht ↦ (ϕ.toHomeomorph (-t)).isOpenMap.mapsTo_interior (hW ht)
    simp only [U, Set.mem_preimage] at hx ⊢
    have h := hback (le_neg_add_iff_le.mpr hab) hx
    dsimp only at h
    rwa [← ϕ.map_add, neg_add_rev, neg_neg, add_neg_cancel_right] at h
  obtain ⟨t, ht⟩ := hK.elim_directed_cover U
    (fun t ↦ isOpen_interior.preimage (ϕ.continuous_toFun (-t)))
    (fun x hx ↦ Set.mem_iUnion.mpr (hcover x hx)) hmono.directed_le
  obtain ⟨u, hu, htu⟩ := exists_ge_ge (0 : τ) t
  exact ⟨u, hu, ht.trans (hmono htu)⟩

/-- If `W` is backward-invariant and its interior meets every orbit through a compact set `K`,
then a trajectory in `K` sufficiently far after time `s` must already be in `W` at time `s`. -/
theorem exists_apply_mem_of_add_le_of_isCompact [AddGroup τ] [Preorder τ] [AddLeftMono τ]
    [AddRightMono τ] [IsDirectedOrder τ] (ϕ : Flow τ α) {W : Set α}
    (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W)
    {K : Set α} (hcover : ∀ x ∈ K, ∃ t : τ, ϕ (-t) x ∈ interior W) (hK : IsCompact K) :
    ∃ T : τ, 0 ≤ T ∧ ∀ (s t : τ) (x : α), T + s ≤ t → ϕ t x ∈ K → ϕ s x ∈ W := by
  obtain ⟨T, hT₀, hT⟩ := ϕ.exists_mapsTo_neg_interior_of_isCompact hW hcover hK
  refine ⟨T, hT₀, fun s t x hst hx ↦ ?_⟩
  have h := interior_subset (hT hx)
  rw [← ϕ.map_add] at h
  exact ϕ.apply_mem_of_le_of_apply_mem hW (le_neg_add_iff_add_le.mpr hst) h

/-- **Times between converging points diverge when no time joins the limits.** In a Hausdorff space,
let `y n → y₀` and `ϕ (t n) (y n) → z₀` along a filter. If no time carries `y₀` to `z₀`, then
`|t n| → ∞`. Indeed, the pairs of points joined by a time of a compact interval `[-K, K]` form a
closed set, which would contain `(y₀, z₀)` if the times `t n` were frequently in `[-K, K]`. -/
theorem tendsto_abs_atTop_of_forall_apply_ne [T2Space α] (ϕ : Flow ℝ α) {y₀ z₀ : α}
    (h : ∀ t, ϕ t y₀ ≠ z₀) {ι : Type*} {l : Filter ι} {y : ι → α} {t : ι → ℝ}
    (hy : Filter.Tendsto y l (nhds y₀))
    (hz : Filter.Tendsto (fun n ↦ ϕ (t n) (y n)) l (nhds z₀)) :
    Filter.Tendsto (fun n ↦ |t n|) l Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun K ↦ ?_
  by_contra hK
  -- The pairs joined by a time in `[-K, K]` are the projection of a closed subset of the product
  -- with the compact interval.
  have hS : IsClosed {w : α × α | ∃ s ∈ Set.Icc (-K) K, ϕ s w.1 = w.2} := by
    have hC : IsClosed {sw : Set.Icc (-K) K × (α × α) | ϕ sw.1 sw.2.1 = sw.2.2} :=
      isClosed_eq (ϕ.continuous (continuous_subtypeVal.comp continuous_fst)
        (continuous_fst.comp continuous_snd)) (continuous_snd.comp continuous_snd)
    convert isClosedMap_snd_of_compactSpace _ hC using 1
    ext w
    simp
  obtain ⟨s, -, hs⟩ := hS.mem_of_frequently_of_tendsto
    ((Filter.not_eventually.1 hK).mono fun n hn ↦ ⟨t n, abs_le.1 (not_le.1 hn).le, rfl⟩)
    (hy.prodMk_nhds hz)
  exact h s hs

/-- **Convergence after a fixed time.** If `ϕ (a n) (x n) → u`, then `ϕ (e + a n) (x n) → ϕ e u` for
every time `e`. -/
theorem tendsto_apply_add_of_tendsto [AddMonoid τ] (ϕ : Flow τ α) {ι : Type*} {l : Filter ι}
    {x : ι → α} {a : ι → τ} {u : α} (hu : Filter.Tendsto (fun n ↦ ϕ (a n) (x n)) l (nhds u))
    (e : τ) : Filter.Tendsto (fun n ↦ ϕ (e + a n) (x n)) l (nhds (ϕ e u)) :=
  (((ϕ.continuous_toFun e).tendsto u).comp hu).congr fun _ ↦ (ϕ.map_add _ _ _).symm

/-- **Convergence along shifted times.** If `ϕ (a n) (x n) → u` and the differences `c n - a n` of
the times converge to `e`, then `ϕ (c n) (x n) → ϕ e u`. -/
theorem tendsto_apply_of_tendsto_sub [AddGroup τ] (ϕ : Flow τ α) {ι : Type*} {l : Filter ι}
    {x : ι → α} {a c : ι → τ} {u : α} {e : τ}
    (hu : Filter.Tendsto (fun n ↦ ϕ (a n) (x n)) l (nhds u))
    (he : Filter.Tendsto (fun n ↦ c n - a n) l (nhds e)) :
    Filter.Tendsto (fun n ↦ ϕ (c n) (x n)) l (nhds (ϕ e u)) :=
  ((ϕ.cont'.tendsto (e, u)).comp (he.prodMk_nhds hu)).congr fun n ↦
    ((congrArg (ϕ · (x n)) (sub_add_cancel (c n) (a n)).symm).trans (ϕ.map_add _ _ _)).symm

/-- **Limits along shifted times.** In a Hausdorff space, suppose that along a proper filter
`ϕ (a n) (x n) → u`, `ϕ (c n) (x n) → f`, and the differences `c n - a n` of the times converge to
`e`. Then `f = ϕ e u`. -/
theorem apply_eq_of_tendsto_sub [AddGroup τ] [T2Space α] (ϕ : Flow τ α) {ι : Type*}
    {l : Filter ι} [l.NeBot] {x : ι → α} {a c : ι → τ} {u f : α} {e : τ}
    (hu : Filter.Tendsto (fun n ↦ ϕ (a n) (x n)) l (nhds u))
    (hf : Filter.Tendsto (fun n ↦ ϕ (c n) (x n)) l (nhds f))
    (he : Filter.Tendsto (fun n ↦ c n - a n) l (nhds e)) :
    ϕ e u = f :=
  tendsto_nhds_unique (ϕ.tendsto_apply_of_tendsto_sub hu he) hf

/-- **Homotopy along flow lines.** Let `p`, `τ₀` and `τ₁` be continuous. Two continuous maps into a
space `Z` embedded in `α` which send each `y` to the flow line of `p y` at the times `τ₀ y` and
`τ₁ y` are homotopic, provided the flow line stays in `Z` at the times in between. -/
theorem homotopic_of_eq_apply {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (ϕ : Flow ℝ α) {ι : Z → α} (hι : Topology.IsEmbedding ι) {F₀ F₁ : C(Y, Z)} {p : Y → α}
    (hp : Continuous p) {τ₀ τ₁ : Y → ℝ} (hτ₀ : Continuous τ₀) (hτ₁ : Continuous τ₁)
    (hF₀ : ∀ y, ι (F₀ y) = ϕ (τ₀ y) (p y)) (hF₁ : ∀ y, ι (F₁ y) = ϕ (τ₁ y) (p y))
    (hZ : ∀ y, ∀ t ∈ Set.Icc (0 : ℝ) 1, ϕ ((1 - t) * τ₀ y + t * τ₁ y) (p y) ∈ Set.range ι) :
    F₀.Homotopic F₁ := by
  choose G hG using fun q : unitInterval × Y ↦ hZ q.2 q.1 q.1.property
  refine ⟨⟨⟨G, ?_⟩, fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · rw [hι.continuous_iff, Function.comp_def]
    simp_rw [hG]
    exact ϕ.continuous (by fun_prop) (hp.comp continuous_snd)
  · exact hι.injective ((hG (0, y)).trans (by simp [hF₀]))
  · exact hι.injective ((hG (1, y)).trans (by simp [hF₁]))

/-- The time-`t` map of a flow of `ℝ` is homotopic to the identity, through the time-`u t` maps with
`u ∈ [0, 1]`. -/
theorem homotopic_id (ϕ : Flow ℝ α) (t : ℝ) :
    (⟨ϕ t, ϕ.continuous_toFun t⟩ : C(α, α)).Homotopic (ContinuousMap.id α) :=
  ϕ.homotopic_of_eq_apply Topology.IsEmbedding.id continuous_id continuous_const continuous_const
    (τ₀ := fun _ ↦ t) (τ₁ := fun _ ↦ 0) (fun _ ↦ rfl) (fun x ↦ (map_zero_apply ϕ x).symm)
    fun _ _ _ ↦ Set.mem_range_self _

/-- On a forward invariant set, the time-`t` map of the flow with `t ≥ 0` is homotopic to the
identity, through the time-`u t` maps with `u ∈ [0, 1]`. -/
theorem homotopic_id_restrict {ϕ : Flow ℝ α} {s : Set α} (hs : IsForwardInvariant ϕ s) {t : ℝ}
    (ht : 0 ≤ t) :
    (ContinuousMap.id s).Homotopic
      ⟨(hs ht).restrict (ϕ t) s s, (ϕ.continuous_toFun t).restrict (hs ht)⟩ :=
  ϕ.homotopic_of_eq_apply Topology.IsEmbedding.subtypeVal continuous_subtypeVal
    continuous_const continuous_const (τ₀ := fun _ ↦ 0) (τ₁ := fun _ ↦ t)
    (fun x ↦ by simp) (fun _ ↦ rfl) fun x u hu ↦
      ⟨⟨ϕ (u * t) x, hs (mul_nonneg hu.1 ht) x.property⟩, by simp⟩

end Flow
