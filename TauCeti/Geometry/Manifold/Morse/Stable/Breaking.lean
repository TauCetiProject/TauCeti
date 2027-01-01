/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Data.Set.Card
import TauCeti.Dynamics.Flow.Breaking
import TauCeti.Dynamics.Flow.ConnectingOrbit
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Order.Interval.Set.Basic

/-!
# Breaking of trajectories and finiteness of index-one trajectories on a compact manifold

Let `f` be a Morse function on a compact boundaryless manifold `M`, and `X` a pseudo-gradient field
adapted to `f` satisfying the Morse–Smale condition. This file proves that for critical points `p`
and `q` with `ind p = ind q + 1`, and a value `c` strictly between `f q` and `f p`, the level slice

`W^u(p) ∩ W^s(q) ∩ {f = c}`

is finite. Since `f` decreases strictly from `f p` to `f q` along every trajectory from `p` to
`q`, each such trajectory crosses the level `c` exactly once, so the slice represents the
unparametrized trajectories from `p` to `q`, which the mod-two Morse boundary counts.

The slice is closed, hence compact, and discrete.

* **Closedness** comes from the way trajectories break. If points of an invariant set disjoint from
  `W^s(x)` accumulate on `W^s(x)`, their orbits follow the limit into `x`, linger there and leave
  along `W^u(x)`, so the closure of the set also meets `W^u(x)` away from `x`. This is
  `Flow.exists_mem_closure_inter_unstableSet_of_mem_closure_inter_stableSet`, applied in a metric
  compatible with the topology of `M`, around a ball containing no other critical point. Iterating
  it, along the strict decrease of `f` through the finitely many critical points, shows that the
  closure of `W^s(q)` meets the stable manifolds only of points from which a chain of trajectories
  runs to `q`, and the closure of `W^u(p)` meets the unstable manifolds only of points to which a
  chain of trajectories runs from `p`. As the Morse index drops along each trajectory under the
  Morse–Smale condition, besides `W^s(q)` itself, the closure of `W^s(q)` meets the stable
  manifolds only of critical points of index larger than `ind q`, and besides `W^u(p)` itself, the
  closure of `W^u(p)` meets the unstable manifolds only of critical points of index smaller than
  `ind p`. When the indices differ by one, a limit of points of the
  slice can therefore only lie on a trajectory from `p` to `q`.
* **Discreteness** comes from transversality: under the Morse–Smale condition the slice is
  discrete when the indices differ by one, by
  `TauCeti.IsAdaptedPseudoGradient.isDiscrete_unstableSet_inter_stableSet_level`.

These are the manifold forms of the results of `TauCeti.Analysis.Calculus.Morse.Breaking` for a
negative-gradient flow on a vector space. On a compact manifold, compactness is supplied by the
ambient space.

## Main results

* `IsAdaptedPseudoGradient.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet` and its time
  reversal: a sequence converging into a stable (respectively unstable) manifold from outside it
  has orbit points, at times tending to `+∞` (respectively `-∞`), converging to the unstable
  (respectively stable) manifold.
* `IsAdaptedPseudoGradient.frequently_mem_or_exists_tendsto_mem_unstableSet`: orbit segments of
  lengths tending to `+∞`, starting near a point of `W^s(x)`, either frequently end near `x`, or
  leave a neighbourhood of `x` before their ends at points converging to a point of `W^u(x)` other
  than `x`.
* `IsAdaptedPseudoGradient.tendsto_atTop_of_tendsto_flow_of_mem_stableSet`: the times taking points
  near `W^s(x)` to points near `W^u(x)` below them tend to `+∞`.
* `IsAdaptedPseudoGradient.tendsto_levelCrossingTime_atTop_of_tendsto_lowerLevelPoint`: so do the
  times at which points near a trajectory broken at a critical point cross a level below it, while
  those at which they cross a level above it tend to `-∞`
  (`IsAdaptedPseudoGradient.tendsto_levelCrossingTime_atBot_of_tendsto_upperLevelPoint`).
* `IsAdaptedPseudoGradient.exists_mem_closure_inter_unstableSet_of_mem_closure_inter_stableSet`
  and its time reversal: limits of trajectories break at a critical point.
* `reflTransGen_of_mem_closure_unstableSet` and its time reversal
  `reflTransGen_of_mem_closure_stableSet`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: if the closure of `W^u(p)` meets `W^u(a)`, then a chain of
  trajectories runs from `p` to `a` (respectively, if the closure of `W^s(q)` meets `W^s(b)`, then
  a chain of trajectories runs from `b` to `q`).
* `IsMorseSmale.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet` and its time
  reversal `IsMorseSmale.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet`, in
  the namespace `TauCeti.IsAdaptedPseudoGradient`:
  the Morse index strictly increases (respectively decreases) at the critical points other than `q`
  (respectively `p`) whose stable (respectively unstable) manifolds meet the closure of `W^s(q)`
  (respectively `W^u(p)`). In particular a critical point `r` has a neighbourhood meeting no
  unstable manifold of another critical point of index at most that of `r`
  (`IsMorseSmale.exists_mem_nhds_forall_manifoldMorseIndex_lt`), and a critical point of index `k`
  one meeting no other unstable manifold of a critical point of index `k`
  (`IsMorseSmale.compl_biUnion_unstableSet_mem_nhds`).
* `IsMorseSmale.nonempty_unstableSet_inter_stableSet_of_mem_closure_unstableSet_inter_unstableSet`
  and its time reversal
  `IsMorseSmale.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet`, in
  the namespace `TauCeti.IsAdaptedPseudoGradient`: when the index drops by exactly one, a critical
  point whose unstable manifold meets the closure of `W^u(p)` is joined to `p` by a trajectory,
  and dually for the stable manifolds meeting the closure of `W^s(q)`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_unstableSet_inter_stableSet_inter_level`:
  an index-one level slice is closed.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.finite_unstableSet_inter_stableSet_inter_level`:
  an index-one level slice is finite.
* `IsMorseSmale.mem_of_tendsto_upperLevelPoint_of_mem_unstableSet` and its time reversal
  `IsMorseSmale.mem_of_tendsto_lowerLevelPoint_of_mem_stableSet`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: when a sequence of `W^u(p)` (respectively `W^s(r)`) breaks at
  a critical point of adjacent index, the limits of its points on an intermediate level lie on a
  trajectory from `p` (respectively to `r`) to (respectively from) that critical point.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (compactness of spaces of trajectories).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {x : M}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)
include hX

/-- **Sequences converging into a stable manifold break at its critical point.** Let `x` be a
point and `u` a sequence converging to a point `y` of the stable manifold `W^s(x)`, with infinitely
many terms off `W^s(x)`. Then along a subsequence, the points of the orbits of `u` at times tending
to `+∞` converge to a point of the unstable manifold `W^u(x)` other than `x`. -/
theorem exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet (hf : IsMorse 𝓘(ℝ, E) f) {y : M}
    (hy : y ∈ hX.flow.stableSet x) {u : ℕ → M} (hu : Tendsto u atTop (𝓝 y))
    (hux : ∃ᶠ n in atTop, u n ∉ hX.flow.stableSet x) :
    ∃ z ∈ hX.flow.unstableSet x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      Tendsto n atTop atTop ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ hX.flow (t k) (u (n k))) atTop (𝓝 z) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hf.eventually_eq_of_mem_criticalPoints x)
  have hK : ∀ z ∈ closedBall x (ε / 2), mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 → z = x := fun z hz hz0 ↦
    hball (closedBall_subset_ball (half_lt_self hε) hz)
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 hz0)
  obtain ⟨z, hz, hzx, n, t, hn, ht, hlim⟩ :=
    Flow.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet (half_pos hε)
      (isClosed_sphere.isCompact)
      (fun w ↦ hX.mem_stableSet_of_forall_mem isClosed_closedBall hK)
      (fun w ↦ hX.mem_unstableSet_of_forall_mem isClosed_closedBall hK) hy hu hux
  refine ⟨z, hz, fun h ↦ ?_, n, t, hn, ht, hlim⟩
  rw [h, dist_self] at hzx
  exact (half_pos hε).ne hzx

/-- **Long orbit segments break at their initial critical point.** Let `u n` converge to a point
`y` of the stable manifold `W^s(x)`, and let times `T n` tend to `+∞`. For every neighbourhood `U`
of `x`, either the endpoints `flow (T n) (u n)` frequently lie in `U`, or the segments leave some
neighbourhood of `x` contained in `U` before their ends: along indices `n k → ∞` and times
`t k → +∞` with `t k ≤ T (n k)`, the points `flow (t k) (u (n k))` converge to a point of the
unstable manifold `W^u(x)` other than `x`. -/
theorem frequently_mem_or_exists_tendsto_mem_unstableSet (hf : IsMorse 𝓘(ℝ, E) f) {y : M}
    (hy : y ∈ hX.flow.stableSet x) {u : ℕ → M} (hu : Tendsto u atTop (𝓝 y)) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) {U : Set M} (hU : U ∈ 𝓝 x) :
    (∃ᶠ n in atTop, hX.flow (T n) (u n) ∈ U) ∨
      ∃ z ∈ hX.flow.unstableSet x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
        Tendsto n atTop atTop ∧ Tendsto t atTop atTop ∧ (∀ k, t k ≤ T (n k)) ∧
          Tendsto (fun k ↦ hX.flow (t k) (u (n k))) atTop (𝓝 z) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  -- A radius `ε / 2` whose closed ball lies in `U` and contains no other critical point.
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem hU (hf.eventually_eq_of_mem_criticalPoints x))
  have hsub : Metric.closedBall x (ε / 2) ⊆ U ∩ _ :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hK : ∀ z ∈ Metric.closedBall x (ε / 2), mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 → z = x :=
    fun z hz hz0 ↦ (hsub hz).2 (mem_criticalPoints_iff_mfderiv_eq_zero.2 hz0)
  refine (Flow.frequently_dist_le_or_exists_tendsto_mem_unstableSet (half_pos hε)
    Metric.isClosed_sphere.isCompact
    (fun w ↦ hX.mem_unstableSet_of_forall_mem Metric.isClosed_closedBall hK) hy hu hT).imp
    (fun h ↦ h.mono fun n hn ↦ (hsub (Metric.mem_closedBall.2 hn)).1) ?_
  rintro ⟨z, hz, hzr, n, t, hn, ht, htT, hlim⟩
  refine ⟨z, hz, fun h ↦ ?_, n, t, hn, ht, htT, hlim⟩
  rw [h, dist_self] at hzr
  exact (half_pos hε).ne hzr

/-- **Sequences converging into an unstable manifold break at its critical point.** Let `x` be a
point and `u` a sequence converging to a point `y` of the unstable manifold `W^u(x)`, with
infinitely many terms off `W^u(x)`. Then along a subsequence, the points of the orbits of `u` at
times tending to `-∞` converge to a point of the stable manifold `W^s(x)` other than `x`. -/
theorem exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet (hf : IsMorse 𝓘(ℝ, E) f) {y : M}
    (hy : y ∈ hX.flow.unstableSet x) {u : ℕ → M} (hu : Tendsto u atTop (𝓝 y))
    (hux : ∃ᶠ n in atTop, u n ∉ hX.flow.unstableSet x) :
    ∃ z ∈ hX.flow.stableSet x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      Tendsto n atTop atTop ∧ Tendsto t atTop atBot ∧
        Tendsto (fun k ↦ hX.flow (t k) (u (n k))) atTop (𝓝 z) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hf.eventually_eq_of_mem_criticalPoints x)
  have hK : ∀ z ∈ closedBall x (ε / 2), mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 → z = x := fun z hz hz0 ↦
    hball (closedBall_subset_ball (half_lt_self hε) hz)
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 hz0)
  obtain ⟨z, hz, hzx, n, t, hn, ht, hlim⟩ :=
    Flow.exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet (half_pos hε)
      (isClosed_sphere.isCompact)
      (fun w ↦ hX.mem_stableSet_of_forall_mem isClosed_closedBall hK)
      (fun w ↦ hX.mem_unstableSet_of_forall_mem isClosed_closedBall hK) hy hu hux
  refine ⟨z, hz, fun h ↦ ?_, n, t, hn, ht, hlim⟩
  rw [h, dist_self] at hzx
  exact (half_pos hε).ne hzx

/-- **Passage times near a critical point diverge.** Let `yₙ` tend to a point `y₀` of `W^s(x)`,
and let times `tₙ` carry `yₙ` along the flow to points tending to a point `z₀` of `W^u(x)` below
`y₀`, `f z₀ < f y₀`, as for the two points of a trajectory broken at `x`. Then `tₙ → +∞`: no time
takes `y₀` to `z₀`, so the times are unbounded (`Flow.tendsto_abs_atTop_of_forall_apply_ne`), and
they are eventually positive since `f` decreases along the flow. -/
theorem tendsto_atTop_of_tendsto_flow_of_mem_stableSet {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX.flow.stableSet x) (hz₀ : z₀ ∈ hX.flow.unstableSet x) (hlt : f z₀ < f y₀)
    {ι : Type*} {l : Filter ι} {y : ι → M} {t : ι → ℝ} (hy : Tendsto y l (𝓝 y₀))
    (hz : Tendsto (fun n ↦ hX.flow (t n) (y n)) l (𝓝 z₀)) :
    Tendsto t l atTop := by
  have hcont : Continuous f := hX.mdifferentiable.continuous
  -- A time taking `y₀` to `z₀` would put both on `W^u(x) ∩ W^s(x)`, where `f` is `f x`.
  have hne : ∀ s, hX.flow s y₀ ≠ z₀ := fun s hs ↦ by
    have h₁ := Flow.le_of_mem_unstableSet_of_antitone
      ((Flow.apply_mem_unstableSet_iff hX.flow s).1 (hs ▸ hz₀)) hcont.continuousAt
      (hX.antitone_flow y₀)
    have h₂ := Flow.le_of_mem_stableSet_of_antitone
      (hs ▸ (Flow.apply_mem_stableSet_iff hX.flow s).2 hy₀) hcont.continuousAt
      (hX.antitone_flow z₀)
    exact (lt_of_lt_of_le hlt (h₁.trans h₂)).false
  have habs := hX.flow.tendsto_abs_atTop_of_forall_apply_ne hne hy hz
  -- Eventually `f` is lower at `Φ_{tₙ} yₙ` than at `yₙ`, so `tₙ > 0`.
  obtain ⟨m, hzm, hmy⟩ := exists_between hlt
  have hpos : ∀ᶠ n in l, 0 < t n := by
    filter_upwards [((hcont.tendsto z₀).comp hz).eventually (gt_mem_nhds hzm),
      ((hcont.tendsto y₀).comp hy).eventually (lt_mem_nhds hmy)] with n hn₁ hn₂
    refine (hX.antitone_flow (y n)).reflect_lt ?_
    rw [Flow.map_zero_apply]
    exact hn₁.trans hn₂
  exact habs.congr' (hpos.mono fun _ hn ↦ abs_of_pos hn)

/-- **Crossing times near a broken trajectory diverge.** Let `yₙ` tend to a point `y₀` of `W^s(b)`,
and let the lower level points of `yₙ` on a level `c` between `f r` and `f b` tend to the level
point of a point `z₀` of a trajectory from `b` to `r`. Then the orbits of `yₙ`, eventually
starting above `c`, cross it at times tending to `+∞` and at points tending to the level point of
`z₀`. -/
theorem tendsto_levelCrossingTime_atTop_of_tendsto_lowerLevelPoint {b r : M} {c : ℝ}
    (hrc : f r < c) (hcb : c < f b) {y₀ : M} (hy₀ : y₀ ∈ hX.flow.stableSet b) {z₀ : M}
    (hz₀ : z₀ ∈ hX.flow.unstableSet b ∩ hX.flow.stableSet r) {ι : Type*} {l : Filter ι}
    {y : ι → M} (hy : Tendsto y l (𝓝 y₀))
    (hz : Tendsto (fun n ↦ hX.lowerLevelPoint c (y n)) l (𝓝 (hX.levelPoint c z₀))) :
    Tendsto (fun n ↦ Flow.levelCrossingTime hX.flow f c (y n)) l atTop ∧
      Tendsto (fun n ↦ hX.flow (Flow.levelCrossingTime hX.flow f c (y n)) (y n)) l
        (𝓝 (hX.levelPoint c z₀)) ∧ ∀ᶠ n in l, c < f (y n) := by
  have hcont : Continuous f := hX.mdifferentiable.continuous
  obtain ⟨hz₁, hz₁c⟩ := hX.mapsTo_levelPoint hrc hcb hz₀
  have hlt : c < f y₀ := hcb.trans_le
    (Flow.le_of_mem_stableSet_of_antitone hy₀ hcont.continuousAt (hX.antitone_flow _))
  have hev : ∀ᶠ n in l, c < f (y n) := ((hcont.tendsto _).comp hy).eventually (lt_mem_nhds hlt)
  have hz' := hz.congr' (hev.mono fun n hn ↦ by rw [hX.lowerLevelPoint_of_lt hn, levelPoint_def])
  exact ⟨hX.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hy₀ hz₁.1 (hz₁c.trans_lt hlt) hy hz',
    hz', hev⟩

/-- **Crossing times near a broken trajectory diverge**, before the critical point. Let `yₙ` tend to
a point `y₀` of `W^u(a)`, and let the upper level points of `yₙ` on a level `c` between `f a` and
`f p` tend to the level point of a point `z₀` of a trajectory from `p` to `a`. Then the orbits
of `yₙ`, eventually starting below `c`, cross it at times tending to `-∞` and at points tending to
the level point of `z₀`. -/
theorem tendsto_levelCrossingTime_atBot_of_tendsto_upperLevelPoint {p a : M} {c : ℝ}
    (hac : f a < c) (hcp : c < f p) {y₀ : M} (hy₀ : y₀ ∈ hX.flow.unstableSet a) {z₀ : M}
    (hz₀ : z₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet a) {ι : Type*} {l : Filter ι}
    {y : ι → M} (hy : Tendsto y l (𝓝 y₀))
    (hz : Tendsto (fun n ↦ hX.upperLevelPoint c (y n)) l (𝓝 (hX.levelPoint c z₀))) :
    Tendsto (fun n ↦ Flow.levelCrossingTime hX.flow f c (y n)) l atBot ∧
      Tendsto (fun n ↦ hX.flow (Flow.levelCrossingTime hX.flow f c (y n)) (y n)) l
        (𝓝 (hX.levelPoint c z₀)) ∧ ∀ᶠ n in l, f (y n) < c := by
  have hcont : Continuous f := hX.mdifferentiable.continuous
  obtain ⟨hz₁, hz₁c⟩ := hX.mapsTo_levelPoint hac hcp hz₀
  have hlt : f y₀ < c := (Flow.le_of_mem_unstableSet_of_antitone hy₀ hcont.continuousAt
    (hX.antitone_flow _)).trans_lt hac
  have hev : ∀ᶠ n in l, f (y n) < c := ((hcont.tendsto _).comp hy).eventually (gt_mem_nhds hlt)
  have hz' := hz.congr' (hev.mono fun n hn ↦ by rw [hX.upperLevelPoint_of_lt hn, levelPoint_def])
  -- The opposite times take the level points back to `yₙ`.
  exact ⟨tendsto_neg_atTop_iff.1 (hX.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hz₁.2 hy₀
    (hlt.trans_eq hz₁c.symm) hz' (by simpa only [Flow.map_neg_apply_map] using hy)), hz', hev⟩

/-- **Limits of trajectories break at a critical point.** Let `x` be a critical point of the Morse
function `f`, and `S` a set invariant under the flow and disjoint from the stable manifold `W^s(x)`.
If the closure of `S` meets `W^s(x)`, then it also meets the unstable manifold `W^u(x)` at a point
other than `x`. -/
theorem exists_mem_closure_inter_unstableSet_of_mem_closure_inter_stableSet
    (hf : IsMorse 𝓘(ℝ, E) f) {S : Set M} (hS : IsInvariant hX.flow S)
    (hSx : Disjoint S (hX.flow.stableSet x)) {y : M} (hy : y ∈ closure S ∩ hX.flow.stableSet x) :
    ∃ z ∈ closure S ∩ hX.flow.unstableSet x, z ≠ x := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  obtain ⟨u, huS, hu⟩ := mem_closure_iff_seq_limit.1 hy.1
  obtain ⟨z, hz, hzx, n, t, -, -, hlim⟩ :=
    hX.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet hf hy.2 hu
      (Frequently.of_forall fun n ↦ hSx.notMem_of_mem_left (huS n))
  exact ⟨z, ⟨mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ hS _ (huS _)), hz⟩, hzx⟩

/-- **Limits of trajectories break at a critical point, in backward time.** Let `x` be a critical
point of the Morse function `f`, and `S` a set invariant under the flow and disjoint from the
unstable manifold `W^u(x)`. If the closure of `S` meets `W^u(x)`, then it also meets the stable
manifold `W^s(x)` at a point other than `x`. -/
theorem exists_mem_closure_inter_stableSet_of_mem_closure_inter_unstableSet
    (hf : IsMorse 𝓘(ℝ, E) f) {S : Set M} (hS : IsInvariant hX.flow S)
    (hSx : Disjoint S (hX.flow.unstableSet x)) {y : M}
    (hy : y ∈ closure S ∩ hX.flow.unstableSet x) :
    ∃ z ∈ closure S ∩ hX.flow.stableSet x, z ≠ x := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  obtain ⟨u, huS, hu⟩ := mem_closure_iff_seq_limit.1 hy.1
  obtain ⟨z, hz, hzx, n, t, -, -, hlim⟩ :=
    hX.exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet hf hy.2 hu
      (Frequently.of_forall fun n ↦ hSx.notMem_of_mem_left (huS n))
  exact ⟨z, ⟨mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ hS _ (huS _)), hz⟩, hzx⟩

omit hX in
/-- **The closure of `W^u(p)` meets only unstable manifolds below `p`.** If a point of the closure
of `W^u(p)` lies on `W^u(a)`, then a chain of trajectories runs from `p` to `a`. -/
theorem reflTransGen_of_mem_closure_unstableSet {hX : IsAdaptedPseudoGradient f X}
    (hf : IsMorse 𝓘(ℝ, E) f) {p a y : M}
    (hy : y ∈ closure (hX.flow.unstableSet p)) (hya : y ∈ hX.flow.unstableSet a) :
    Relation.ReflTransGen hX.FlowsTo p a := by
  -- Break the limit at `a` and follow the incoming orbit back to the previous critical point `b`,
  -- with `f a < f b`; then induct on the number of critical points with value above `f a`.
  induction hn : {c ∈ criticalPoints 𝓘(ℝ, E) f | f a < f c}.ncard
    using Nat.strong_induction_on generalizing a y with
  | _ n ih =>
    rcases eq_or_ne p a with rfl | hpa
    · exact Relation.ReflTransGen.refl
    obtain ⟨z, hz, hza⟩ := hX.exists_mem_closure_inter_stableSet_of_mem_closure_inter_unstableSet
      hf (Flow.isInvariant_unstableSet _ p) (Flow.disjoint_unstableSet hpa) ⟨hy, hya⟩
    obtain ⟨b, hb, hzb⟩ := hX.exists_tendsto_atBot z
    have hzb : z ∈ hX.flow.unstableSet b := Flow.mem_unstableSet.2 hzb
    have hba : b ≠ a := fun hba ↦
      hza (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hba ▸ hzb, hz.2⟩)
    have hab := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hba ⟨hzb, hz.2⟩
    have hab : f a < f b := hab.1.trans hab.2
    -- Count the values above via the values below in the order dual.
    have hlt : {c ∈ criticalPoints 𝓘(ℝ, E) f | f b < f c}.ncard <
        {c ∈ criticalPoints 𝓘(ℝ, E) f | f a < f c}.ncard := by
      simpa only [Function.comp_apply, OrderDual.toDual_lt_toDual] using
        Set.ncard_sep_lt_lt_ncard_sep_lt (f := OrderDual.toDual ∘ f)
          (mem_criticalPoints_iff_mfderiv_eq_zero.2 hb) (OrderDual.toDual_lt_toDual.2 hab)
          (hf.finite_criticalPoints.subset (sep_subset _ _))
    exact (ih _ (hn ▸ hlt) hz.1 hzb rfl).tail (flowsTo_iff.2 ⟨z, hzb, hz.2⟩)

omit hX in
/-- **The closure of `W^s(q)` meets only stable manifolds above `q`.** If a point of the closure of
`W^s(q)` lies on `W^s(b)`, then a chain of trajectories runs from `b` to `q`. -/
theorem reflTransGen_of_mem_closure_stableSet {hX : IsAdaptedPseudoGradient f X}
    (hf : IsMorse 𝓘(ℝ, E) f) {q b y : M}
    (hy : y ∈ closure (hX.flow.stableSet q)) (hyb : y ∈ hX.flow.stableSet b) :
    Relation.ReflTransGen hX.FlowsTo b q := by
  -- Break the limit at `b` and follow the outgoing orbit to the next critical point `a`, with
  -- `f a < f b`; then induct on the number of critical points with value below `f b`.
  induction hn : {c ∈ criticalPoints 𝓘(ℝ, E) f | f c < f b}.ncard
    using Nat.strong_induction_on generalizing b y with
  | _ n ih =>
    rcases eq_or_ne q b with rfl | hqb
    · exact Relation.ReflTransGen.refl
    obtain ⟨z, hz, hzb⟩ := hX.exists_mem_closure_inter_unstableSet_of_mem_closure_inter_stableSet
      hf (Flow.isInvariant_stableSet _ q) (Flow.disjoint_stableSet hqb) ⟨hy, hyb⟩
    obtain ⟨a, ha, hza⟩ := hX.exists_tendsto_atTop z
    have hza : z ∈ hX.flow.stableSet a := Flow.mem_stableSet.2 hza
    have hba : b ≠ a := fun hba ↦
      hzb (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hz.2, hba ▸ hza⟩)
    have hab := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hba ⟨hz.2, hza⟩
    have hab : f a < f b := hab.1.trans hab.2
    have hlt := Set.ncard_sep_lt_lt_ncard_sep_lt (mem_criticalPoints_iff_mfderiv_eq_zero.2 ha) hab
      (hf.finite_criticalPoints.subset (sep_subset _ _))
    exact .head (flowsTo_iff.2 ⟨z, hz.2, hza⟩) (ih _ (hn ▸ hlt) hz.1 hza rfl)

omit hX in
/-- **The Morse index increases along a broken forward limit.** Under the Morse–Smale condition, if
the closure of the stable manifold of a critical point `q` meets the stable manifold of a different
critical point `b`, then `ind q < ind b`. -/
theorem IsMorseSmale.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {b q : M}
    (hbq : b ≠ q)
    (hne : (closure (hX.flow.stableSet q) ∩ hX.flow.stableSet b).Nonempty) :
    manifoldMorseIndex 𝓘(ℝ, E) f q < manifoldMorseIndex 𝓘(ℝ, E) f b :=
  let ⟨_, hy, hyb⟩ := hne
  h.manifoldMorseIndex_lt_of_reflTransGen hf (reflTransGen_of_mem_closure_stableSet hf hy hyb)
    hbq.symm

omit hX in
/-- **The Morse index decreases along a broken backward limit.** Under the Morse–Smale condition, if
the closure of the unstable manifold of a point `p` meets the unstable manifold of a different
critical point `a`, then `ind a < ind p`. -/
theorem IsMorseSmale.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {a p : M}
    (hap : a ≠ p)
    (hne : (closure (hX.flow.unstableSet p) ∩ hX.flow.unstableSet a).Nonempty) :
    manifoldMorseIndex 𝓘(ℝ, E) f a < manifoldMorseIndex 𝓘(ℝ, E) f p :=
  let ⟨_, hy, hya⟩ := hne
  h.manifoldMorseIndex_lt_of_reflTransGen hf (reflTransGen_of_mem_closure_unstableSet hf hy hya)
    hap

omit hX in
/-- **Unstable manifolds near a critical point.** Under the Morse–Smale condition, a critical point
`r` has a neighbourhood which meets no unstable manifold of another critical point of index at most
that of `r`. -/
theorem IsMorseSmale.exists_mem_nhds_forall_manifoldMorseIndex_lt
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {r : M}
    (hr : r ∈ criticalPoints 𝓘(ℝ, E) f) :
    ∃ O ∈ 𝓝 r, ∀ r' ∈ criticalPoints 𝓘(ℝ, E) f, r' ≠ r → ∀ y ∈ O, y ∈ hX.flow.unstableSet r' →
      manifoldMorseIndex 𝓘(ℝ, E) f r < manifoldMorseIndex 𝓘(ℝ, E) f r' := by
  set S : Set M := {r' ∈ criticalPoints 𝓘(ℝ, E) f | r ∉ closure (hX.flow.unstableSet r')}
  have hS : S.Finite := hf.finite_criticalPoints.subset (sep_subset _ _)
  refine ⟨(⋃ r' ∈ S, closure (hX.flow.unstableSet r'))ᶜ,
    (hS.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl.mem_nhds ?_,
    fun r' hr' hne y hy hyr ↦ ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun r' hr' ↦ hr'.2
  · have hrcl : r ∈ closure (hX.flow.unstableSet r') := by
      by_contra hcl
      exact hy (mem_biUnion (x := r') ⟨hr', hcl⟩ (subset_closure hyr))
    exact h.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf hne.symm
      ⟨r, hrcl, hX.mem_unstableSet_self hr⟩

omit hX in
/-- **Unstable manifolds of the same dimension are locally separated.** Under the Morse–Smale
condition, a critical point `p` of index `k` has a neighbourhood which meets no unstable manifold of
another critical point of index `k`. -/
theorem IsMorseSmale.compl_biUnion_unstableSet_mem_nhds {k : ℕ} {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k}) :
    (⋃ p' ∈ {p' : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} | p' ≠ p},
      hX.flow.unstableSet p'.val.val)ᶜ ∈ 𝓝 p.val.val := by
  obtain ⟨O, hO, hOlt⟩ := h.exists_mem_nhds_forall_manifoldMorseIndex_lt hf p.val.property
  refine Filter.mem_of_superset hO fun y hy ↦ ?_
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  intro p' hp' hmem
  -- a point of `W^u(p')` near `p` would give `ind p < ind p'`, although both are `k`
  refine (hOlt p'.val.val p'.val.property (fun he ↦ hp' (Subtype.ext (Subtype.ext he))) y hy
    hmem).ne ?_
  rw [p.property, p'.property]

namespace IsMorseSmale

omit hX in
/-- **A broken backward limit at an adjacent index is a trajectory.** Under the Morse–Smale
condition, if the closure of the unstable manifold of a point `p` meets the unstable manifold of a
different critical point `a` with `ind a + 1 = ind p`, then some trajectory runs from `p` to `a`. -/
theorem nonempty_unstableSet_inter_stableSet_of_mem_closure_unstableSet_inter_unstableSet
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {a p : M}
    (hap : a ≠ p)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hne : (closure (hX.flow.unstableSet p) ∩ hX.flow.unstableSet a).Nonempty) :
    (hX.flow.unstableSet p ∩ hX.flow.stableSet a).Nonempty := by
  -- Break the limit at `a`: the closure of `W^u(p)` meets `W^s(a)` at a point `z ≠ a`, which lies
  -- on a trajectory from some critical point `c` to `a`. No index fits strictly between those of
  -- `a` and `p`, so `c = p`.
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz, hza⟩ := hX.exists_mem_closure_inter_stableSet_of_mem_closure_inter_unstableSet hf
    (Flow.isInvariant_unstableSet _ p) (Flow.disjoint_unstableSet hap.symm) hy
  obtain ⟨c, -, hzc⟩ := hX.exists_tendsto_atBot z
  have hzc : z ∈ hX.flow.unstableSet c := Flow.mem_unstableSet.2 hzc
  by_cases hcp : c = p
  · exact ⟨z, hcp ▸ hzc, hz.2⟩
  have hca : c ≠ a := fun hca ↦
    hza (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hca ▸ hzc, hz.2⟩)
  have h₁ := h.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf hcp
    ⟨z, hz.1, hzc⟩
  have h₂ := h.manifoldMorseIndex_lt hf hca ⟨z, hzc, hz.2⟩
  omega

omit hX in
/-- **A broken forward limit at an adjacent index is a trajectory.** Under the Morse–Smale
condition, if the closure of the stable manifold of a point `q` meets the stable manifold of a
different critical point `b` with `ind b = ind q + 1`, then some trajectory runs from `b` to `q`. -/
theorem nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {b q : M}
    (hbq : b ≠ q)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f b = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hne : (closure (hX.flow.stableSet q) ∩ hX.flow.stableSet b).Nonempty) :
    (hX.flow.unstableSet b ∩ hX.flow.stableSet q).Nonempty := by
  -- Break the limit at `b`: the closure of `W^s(q)` meets `W^u(b)` at a point `z ≠ b`, which lies
  -- on a trajectory from `b` to some critical point `c`. No index fits strictly between those of
  -- `q` and `b`, so `c = q`.
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz, hzb⟩ := hX.exists_mem_closure_inter_unstableSet_of_mem_closure_inter_stableSet hf
    (Flow.isInvariant_stableSet _ q) (Flow.disjoint_stableSet hbq.symm) hy
  obtain ⟨c, -, hzc⟩ := hX.exists_tendsto_atTop z
  have hzc : z ∈ hX.flow.stableSet c := Flow.mem_stableSet.2 hzc
  by_cases hcq : c = q
  · exact ⟨z, hz.2, hcq ▸ hzc⟩
  have hbc : b ≠ c := fun hbc ↦
    hzb (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hz.2, hbc ▸ hzc⟩)
  have h₁ := h.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf hcq
    ⟨z, hz.1, hzc⟩
  have h₂ := h.manifoldMorseIndex_lt hf hbc ⟨z, hz.2, hzc⟩
  omega

end IsMorseSmale

omit hX in
/-- **An index-one level slice is closed.** Under the Morse–Smale condition, if the critical points
`p` and `q` have Morse indices differing by one, then the points of the trajectories from `p` to `q`
lying on a level `c` strictly between `f q` and `f p` form a closed set. -/
theorem IsMorseSmale.isClosed_unstableSet_inter_stableSet_inter_level
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {p q : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) {c : ℝ}
    (hc : f q < c ∧ c < f p) :
    IsClosed (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {z | f z = c}) := by
  have hdf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f := hf.contMDiff.mdifferentiable (by simp)
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  have hyU : y ∈ closure (hX.flow.unstableSet p) :=
    closure_mono (inter_subset_left.trans inter_subset_left) hy
  have hyS : y ∈ closure (hX.flow.stableSet q) :=
    closure_mono (inter_subset_left.trans inter_subset_right) hy
  have hyc : f y = c := (isClosed_eq hdf.continuous continuous_const).closure_subset
    (closure_mono inter_subset_right hy)
  -- The limit `y` lies on a trajectory from some critical point `a` to some critical point `b`.
  obtain ⟨a, -, hya⟩ := hX.exists_tendsto_atBot y
  obtain ⟨b, -, hyb⟩ := hX.exists_tendsto_atTop y
  have hya : y ∈ hX.flow.unstableSet a := Flow.mem_unstableSet.2 hya
  have hyb : y ∈ hX.flow.stableSet b := Flow.mem_stableSet.2 hyb
  -- A trajectory from a critical point to itself is constant, and lies off the level `c`.
  have hne : ∀ {x}, f x ≠ c → y ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet x → False :=
    fun hx hy' ↦ hx (hX.eq_of_mem_unstableSet_inter_stableSet hy' ▸ hyc)
  have hba : manifoldMorseIndex 𝓘(ℝ, E) f b ≤ manifoldMorseIndex 𝓘(ℝ, E) f a := by
    by_cases hab : a = b
    · rw [hab]
    · exact (h.manifoldMorseIndex_lt hf hab ⟨y, hya, hyb⟩).le
  -- The index of `a` is at most that of `p`, with equality only if `a = p`, and the index of `b`
  -- is at least that of `q`, with equality only if `b = q`. As the two differ by one, `a = p` and
  -- `b = q`: any other configuration forces a constant trajectory through `y` at `p` or `q`.
  have hap : a = p ∨ manifoldMorseIndex 𝓘(ℝ, E) f a < manifoldMorseIndex 𝓘(ℝ, E) f p :=
    or_iff_not_imp_left.2 fun hap ↦
      h.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf hap
        ⟨y, hyU, hya⟩
  have hbq : b = q ∨ manifoldMorseIndex 𝓘(ℝ, E) f q < manifoldMorseIndex 𝓘(ℝ, E) f b :=
    or_iff_not_imp_left.2 fun hbq ↦
      h.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf hbq ⟨y, hyS, hyb⟩
  have hab : a ≠ b := by
    rintro rfl
    rcases hap with rfl | hap
    · exact hne hc.2.ne' ⟨hya, hyb⟩
    rcases hbq with rfl | hbq
    · exact hne hc.1.ne ⟨hya, hyb⟩
    omega
  have hlt := h.manifoldMorseIndex_lt hf hab ⟨y, hya, hyb⟩
  obtain rfl : a = p := by
    rcases hap with hap | hap
    · exact hap
    rcases hbq with rfl | hbq <;> omega
  obtain rfl : b = q := by
    rcases hbq with hbq | hbq
    · exact hbq
    omega
  exact ⟨⟨hya, hyb⟩, hyc⟩

omit hX in
/-- **Finiteness of the index-one trajectories.** Under the Morse–Smale condition, if the critical
points `p` and `q` have Morse indices differing by one, then only finitely many trajectories run
from `p` to `q`: their points on any level `c` form a finite set, which is empty unless `c` lies
strictly between `f q` and `f p`. This is the finiteness behind the coefficients of the mod-two
Morse boundary. -/
theorem IsMorseSmale.finite_unstableSet_inter_stableSet_inter_level
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {p q : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) (c : ℝ) :
    (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {z | f z = c}).Finite := by
  by_cases hc : f q < c ∧ c < f p
  · exact (h.isClosed_unstableSet_inter_stableSet_inter_level hf hind hc).isCompact.finite
      (hX.isDiscrete_unstableSet_inter_stableSet_level hf hind
        fun _ hy ↦ h.span_mtangentConeAt_sup_eq_top hy.1)
  · -- Outside `(f q, f p)` the slice is empty.
    have hpq : p ≠ q := ne_of_manifoldMorseIndex_eq_add_one hind
    refine finite_empty.subset fun y hy ↦ hc ?_
    exact hy.2 ▸ hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpq hy.1

/-! ### Level points near a broken trajectory -/

namespace IsMorseSmale

omit hX in
/-- **Level points of a sequence breaking at the source.** Let `u n` be points of `W^u(p)`
converging to a point `y` of `W^u(a)`, where `ind p = ind a + 1`. If the points of their orbits on
the levels `max (f (u n)) c`, for `f a < c < f p`, converge to `w`, then `w` lies on a trajectory
from `p` to `a`, on the level `c`: the orbits of the `u n` break at `a`, and their level points
follow the first component. -/
theorem mem_of_tendsto_upperLevelPoint_of_mem_unstableSet {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {p a y w : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f a + 1)
    (hy : y ∈ hX.flow.unstableSet a) {c : ℝ} (hac : f a < c) (hcp : c < f p) {u : ℕ → M}
    (hu : ∀ n, u n ∈ hX.flow.unstableSet p) (hlim : Tendsto u atTop (𝓝 y))
    (hw : Tendsto (fun n ↦ hX.upperLevelPoint c (u n)) atTop (𝓝 w)) :
    w ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet a ∧ f w = c := by
  have hpa : p ≠ a := ne_of_manifoldMorseIndex_eq_add_one hind
  have hcont : Continuous f := hX.mdifferentiable.continuous
  -- Flowing backward, the `u n` accumulate at a point `z ≠ a` of `W^s(a)`.
  obtain ⟨z, hz, hza, n, t, hn, -, hzlim⟩ :=
    hX.exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet hf hy hlim
      (Frequently.of_forall fun k ↦ (Flow.disjoint_unstableSet hpa).notMem_of_mem_left (hu k))
  -- The backward limit of `z` is `p`, as no index fits strictly between those of `a` and `p`.
  obtain ⟨p', -, hp'⟩ := hX.exists_tendsto_atBot z
  have hzp' : z ∈ hX.flow.unstableSet p' := Flow.mem_unstableSet.2 hp'
  have hzcl : z ∈ closure (hX.flow.unstableSet p) := mem_closure_of_tendsto hzlim
    (.of_forall fun k ↦ (Flow.apply_mem_unstableSet_iff _ _).2 (hu _))
  have hp'a : p' ≠ a := by
    rintro rfl
    exact hza (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hzp', hz⟩)
  have hlt := h.manifoldMorseIndex_lt hf hp'a ⟨z, hzp', hz⟩
  obtain rfl : p = p' := by
    by_contra hne
    have := h.manifoldMorseIndex_lt_of_reflTransGen hf
      (reflTransGen_of_mem_closure_unstableSet hf hzcl hzp') (Ne.symm hne)
    omega
  -- Eventually the `u n` lie below the level `c`, so their orbits cross it.
  have hya : f y ≤ f a :=
    Flow.le_of_mem_unstableSet_of_antitone hy hcont.continuousAt (hX.antitone_flow y)
  have hbelow₀ := (hcont.tendsto y).comp hlim |>.eventually (gt_mem_nhds (hya.trans_lt hac))
  have hw' : Tendsto (fun m ↦ hX.levelPoint c (u m)) atTop (𝓝 w) :=
    hw.congr' (hbelow₀.mono fun m hm ↦ hX.upperLevelPoint_of_lt hm)
  have hbelow : ∀ᶠ k in atTop, f (u (n k)) < c := hn.eventually hbelow₀
  have hex : ∀ᶠ k in atTop, ∃ s, f (hX.flow s (u (n k))) = c :=
    hbelow.mono fun k hk ↦ hX.exists_flow_eq_of_mem_unstableSet (hu _) hcp hk
  -- The level points of the shifted points converge to the level point of `z`.
  have h1 := hX.tendsto_levelPoint ⟨hzp', hz⟩ hac hcp hzlim (hex.mono fun k ⟨s, hs⟩ ↦
    ⟨s - t k, by rwa [← Flow.map_add, sub_add_cancel]⟩)
  have h2 : ∀ᶠ k in atTop,
      hX.levelPoint c (hX.flow (t k) (u (n k))) = hX.levelPoint c (u (n k)) := by
    filter_upwards [hbelow, hex] with k hk hk'
    obtain ⟨a', hpa', hxa'⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet
      (hu (n k)) (Set.ne_of_mem_Ioo_apply ⟨hk, hcp⟩).symm
    exact hX.levelPoint_flow hpa' hxa' hk' _
  obtain ⟨hmem, hc⟩ := hX.mapsTo_levelPoint hac hcp ⟨hzp', hz⟩
  exact tendsto_nhds_unique (hw'.comp hn) (h1.congr' h2) ▸ ⟨hmem, hc⟩

omit hX in
/-- **Level points of a sequence breaking at the target.** Let `u n` be points of `W^s(r)`
converging to a point `y` of `W^s(b)`, where `ind b = ind r + 1`. If the points of their orbits on
the levels `min (f (u n)) c`, for `f r < c < f b`, converge to `w`, then `w` lies on a trajectory
from `b` to `r`, on the level `c`: the orbits of the `u n` break at `b`, and their level points
follow the last component. -/
theorem mem_of_tendsto_lowerLevelPoint_of_mem_stableSet {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {b r y w : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f b = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (hy : y ∈ hX.flow.stableSet b) {c : ℝ} (hrc : f r < c) (hcb : c < f b) {u : ℕ → M}
    (hu : ∀ n, u n ∈ hX.flow.stableSet r) (hlim : Tendsto u atTop (𝓝 y))
    (hw : Tendsto (fun n ↦ hX.lowerLevelPoint c (u n)) atTop (𝓝 w)) :
    w ∈ hX.flow.unstableSet b ∩ hX.flow.stableSet r ∧ f w = c := by
  -- Reversing the pseudo-gradient, the sequence breaks at the source for `-X`, with the Morse
  -- indices `n - ind` of `-f`.
  have hb := hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX.mfderiv_eq_zero_of_mem_stableSet hy)
  have hr := hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX.mfderiv_eq_zero_of_mem_stableSet (hu 0))
  have hrev := (h.neg hf).mem_of_tendsto_upperLevelPoint_of_mem_unstableSet hf.neg
    (hb.manifoldMorseIndex_neg_eq_add_one_of_eq_add_one hr hind)
    (by rwa [← hX.stableSet_eq_unstableSet_neg hf]) (neg_lt_neg hcb) (neg_lt_neg hrc)
    (fun n ↦ by rw [← hX.stableSet_eq_unstableSet_neg hf]; exact hu n) hlim
    (hw.congr fun n ↦ hX.lowerLevelPoint_eq_upperLevelPoint_neg hf (hu n) hrc)
  rw [← hX.stableSet_eq_unstableSet_neg hf, ← hX.unstableSet_eq_stableSet_neg hf, Pi.neg_apply,
    neg_inj] at hrev
  exact ⟨⟨hrev.1.2, hrev.1.1⟩, hrev.2⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
