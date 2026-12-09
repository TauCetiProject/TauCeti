/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
-- Private: used only to send the exit times to infinity.
import Mathlib.Order.Filter.AtTopBot.Archimedean
-- Private: used only to extract a convergent subsequence of exit points.
import Mathlib.Topology.Sequences

/-!
# Breaking of orbits between stable and unstable sets

Let `φ` be a real flow on a pseudometric space, and let `x` be a point and `r > 0` a radius
whose sphere is compact. Assume that every forward orbit trapped in the closed ball of radius `r`
about `x` converges to `x`, and so does every trapped backward orbit. Suppose that points `u n`,
infinitely many of which lie outside the stable set `W^s(x)`, converge to a point `y` of `W^s(x)`.
Then the orbits of these `u n` follow the orbit of `y` into the ball, linger near `x` for longer
and longer, and must eventually leave it again. Their exit points, reached at times tending to
`+∞`, accumulate at a point of the sphere of radius `r` lying in the unstable set `W^u(x)`.

This is the mechanism by which a sequence of trajectories converges to a *broken* trajectory: the
limit of the orbits of the `u n` runs along the orbit of `y` into `x` and leaves `x` along an orbit
of `W^u(x)`. Iterating it at the successive rest points is the core of the compactness theorem for
spaces of Morse trajectories. The trapping hypotheses are stated for an arbitrary flow; for a
negative gradient flow they follow from the absence of other critical points in the ball
(`TauCeti.Analysis.Calculus.Morse.Breaking`).

## Main declarations

* `Flow.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet`: exit points of the orbits of
  the `u n`, taken at times tending to `+∞`, converge to a point of `W^u(x)` at distance `r`
  from `x`.
* `Flow.exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet`: the time-reversed statement.
* `Flow.frequently_dist_le_or_exists_tendsto_mem_unstableSet`: orbit segments of lengths tending
  to `+∞`, starting at the `u n`, either end in the closed ball of radius `r` about `x`, or leave
  it before their ends, at exit points accumulating at a point of `W^u(x)` at distance `r`.
* `Flow.exists_mem_closure_inter_unstableSet_of_mem_closure_inter_stableSet` and
  `Flow.exists_mem_closure_inter_stableSet_of_mem_closure_inter_unstableSet`: the closure of an
  invariant set disjoint from `W^s(x)` (respectively `W^u(x)`) that meets `W^s(x)` (respectively
  `W^u(x)`) also meets `W^u(x)` (respectively `W^s(x)`) on the sphere of radius `r`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (compactness of spaces of trajectories).
-/

public section

open Filter Metric Set Topology

namespace Flow

variable {α : Type*} [PseudoMetricSpace α] {φ : _root_.Flow ℝ α} {x : α} {r : ℝ}

/-- Points close enough to the limit of a forward orbit stay within any prescribed distance
of it for any prescribed compact stretch of time. -/
private theorem eventually_forall_Icc_dist_lt {y : α} (hy : y ∈ stableSet φ x)
    (hr : 0 < r) (T : ℝ) :
    ∀ᶠ w in 𝓝 x, ∀ τ ∈ Icc 0 T, dist (φ τ w) x < r := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ ↦ ?_
  -- In a pseudometric space, a limiting point is fixed up to distance zero.
  have hfix : dist (φ τ x) x = 0 := by
    refine tendsto_nhds_unique_dist
      (((φ.continuous_toFun τ).tendsto x).comp (mem_stableSet.1 hy)) ?_
    simpa only [Function.comp_def, ← φ.map_add, add_comm] using
      mem_stableSet.1 (isInvariant_stableSet φ x τ hy)
  have hcont : ContinuousAt (fun p : α × ℝ ↦ φ p.2 p.1) (x, τ) :=
    (φ.continuous continuous_snd continuous_fst).continuousAt
  exact hcont.tendsto (isOpen_ball.mem_nhds (mem_ball.2 (hfix.trans_lt hr)))

/-- **The first exit time.** If a continuous function `g` stays below `r` on `[s, s + k]` and
exceeds `r` at a time `b ≥ s`, then it first reaches `r` after `s` at a time `t ∈ [s + k, b]`, and
it is at most `r` on `[s, t]`. -/
private theorem exists_first_eq {g : ℝ → ℝ} (hg : Continuous g) {s b : ℝ} {k : ℕ}
    (hin : ∀ τ ∈ Icc s (s + k), g τ < r) (hsb : s ≤ b) (hbr : r < g b) :
    ∃ t, s + k ≤ t ∧ t ≤ b ∧ g t = r ∧ ∀ τ ∈ Icc s t, g τ ≤ r := by
  -- The exit time `t` is the first time after `s` at which `g` reaches `r`.
  set A : Set ℝ := {τ ∈ Icc s b | r ≤ g τ}
  have hAne : A.Nonempty := ⟨b, ⟨hsb, le_rfl⟩, hbr.le⟩
  have hAbdd : BddBelow A := ⟨s, fun τ hτ ↦ hτ.1.1⟩
  have htA : sInf A ∈ A :=
    (isClosed_Icc.inter (isClosed_le continuous_const hg)).csInf_mem hAne hAbdd
  set t := sInf A
  have hbefore : ∀ τ ∈ Ico s t, g τ < r := fun τ hτ ↦ by
    by_contra! hle
    exact (not_le.2 hτ.2) (csInf_le hAbdd ⟨⟨hτ.1, hτ.2.le.trans htA.1.2⟩, hle⟩)
  have hst : s < t := lt_of_le_of_ne htA.1.1 fun hst ↦ by
    have := hin s ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    rw [hst] at this
    linarith [htA.2]
  have hgt : g t ≤ r := by
    have hcl : t ∈ closure (Ico s t) := by
      rw [closure_Ico hst.ne]
      exact right_mem_Icc.2 hst.le
    simpa only [closure_Iic, mem_Iic] using
      map_mem_closure hg hcl fun τ hτ ↦ mem_Iic.2 (hbefore τ hτ).le
  refine ⟨t, le_csInf hAne fun τ hτ ↦ ?_, htA.1.2, le_antisymm hgt htA.2,
    fun τ hτ ↦ (eq_or_lt_of_le hτ.2).elim (fun h ↦ h ▸ hgt) fun h ↦ (hbefore τ ⟨hτ.1, h⟩).le⟩
  by_contra! hlt
  exact (not_le.2 (hin τ ⟨hτ.1.1, hlt.le⟩)) hτ.2

/-- The orbits of points close to `x`, for an orbit `y` converging to `x`, stay in the open ball of
radius `r` about `x` for the time `k`, after the time `s` at which the orbit of `y` comes close to
`x`. -/
private theorem exists_forall_Icc_dist_lt {y : α} (hy : y ∈ stableSet φ x) (hr : 0 < r)
    {u : ℕ → α} (hu : Tendsto u atTop (𝓝 y)) (k : ℕ) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ᶠ n in atTop, ∀ τ ∈ Icc s (s + k), dist (φ τ (u n)) x < r := by
  -- An open neighbourhood `U` of `x` all of whose points stay in the open ball for time `k`.
  obtain ⟨U, hUV, hUo, hxU⟩ := _root_.mem_nhds_iff.1
    (eventually_forall_Icc_dist_lt hy hr k)
  -- The orbit of `y` enters `U` at some time `s ≥ 0`, and so do the orbits of nearby `u n`.
  obtain ⟨s, hsU, hs0⟩ :=
    (((mem_stableSet.1 hy).eventually (hUo.mem_nhds hxU)).and (eventually_ge_atTop 0)).exists
  refine ⟨s, hs0, ?_⟩
  filter_upwards [((φ.continuous_toFun s).tendsto y).comp hu |>.eventually (hUo.mem_nhds hsU)]
    with n hnU τ hτ
  have := hUV hnU (τ - s) ⟨sub_nonneg.2 hτ.1, by linarith [hτ.2]⟩
  rwa [Function.comp_apply, ← φ.map_add, sub_add_cancel] at this

/-- One step of the construction: for every `k`, some `u n` with `n ≥ k` enters the ball of radius
`r` about `x` at a time `s ≥ 0` and, at least `k` units of time later, reaches its boundary for the
first time. -/
private theorem exists_exit (hr : 0 < r)
    (hfwd : ∀ w, (∀ t, 0 ≤ t → φ t w ∈ closedBall x r) → w ∈ stableSet φ x)
    {y : α} (hy : y ∈ stableSet φ x) {u : ℕ → α} (hu : Tendsto u atTop (𝓝 y))
    (hux : ∃ᶠ n in atTop, u n ∉ stableSet φ x) (k : ℕ) :
    ∃ n, k ≤ n ∧ ∃ s t : ℝ, 0 ≤ s ∧ s + k ≤ t ∧ dist (φ t (u n)) x = r ∧
      ∀ τ ∈ Icc s t, dist (φ τ (u n)) x ≤ r := by
  obtain ⟨s, hs0, hev⟩ := exists_forall_Icc_dist_lt hy hr hu k
  obtain ⟨n, hkn, hns, hin⟩ := (hux.and_eventually hev).forall_exists_of_atTop k
  have hg : Continuous fun τ ↦ dist (φ τ (u n)) x :=
    (φ.continuous continuous_id continuous_const).dist continuous_const
  -- The orbit of `u n` is not trapped in the closed ball forever, since `u n` is not in the
  -- stable set.
  obtain ⟨τ₀, hτ₀, hτ₀r⟩ : ∃ τ₀, 0 ≤ τ₀ ∧ r < dist (φ (τ₀ + s) (u n)) x := by
    by_contra! htrap
    refine hns ?_
    have hmem := hfwd (φ s (u n)) fun τ hτ ↦ by
      rw [mem_closedBall, ← φ.map_add]
      exact htrap τ hτ
    exact (apply_mem_stableSet_iff φ s).1 hmem
  obtain ⟨t, hst, -, hdist, hball⟩ := exists_first_eq hg hin (by linarith) hτ₀r
  exact ⟨n, hkn, s, t, hs0, hst, hdist, hball⟩

/-- One step of the construction for orbit segments: if the endpoints `φ (T n) (u n)` eventually
lie outside the closed ball of radius `r` about `x`, then for every `k` some `u n` with `n ≥ k`
enters the ball at a time `s ≥ 0` and, at least `k` units of time later but not after `T n`,
reaches its boundary for the first time. -/
private theorem exists_exit_le (hr : 0 < r) {y : α} (hy : y ∈ stableSet φ x) {u : ℕ → α}
    (hu : Tendsto u atTop (𝓝 y)) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hout : ∀ᶠ n in atTop, r < dist (φ (T n) (u n)) x) (k : ℕ) :
    ∃ n, k ≤ n ∧ ∃ s t : ℝ, 0 ≤ s ∧ s + k ≤ t ∧ t ≤ T n ∧ dist (φ t (u n)) x = r ∧
      ∀ τ ∈ Icc s t, dist (φ τ (u n)) x ≤ r := by
  obtain ⟨s, hs0, hev⟩ := exists_forall_Icc_dist_lt hy hr hu k
  obtain ⟨N, hN⟩ := (hev.and (hout.and (hT.eventually_ge_atTop s))).exists_forall_of_atTop
  set n := max k N
  obtain ⟨hin, hTn, hsT⟩ := hN n (le_max_right _ _)
  have hg : Continuous fun τ ↦ dist (φ τ (u n)) x :=
    (φ.continuous continuous_id continuous_const).dist continuous_const
  obtain ⟨t, hst, htT, hdist, hball⟩ := exists_first_eq hg hin hsT hTn
  exact ⟨n, le_max_left _ _, s, t, hs0, hst, htT, hdist, hball⟩

/-- The exit points of orbits that stay in the closed ball of radius `r` about `x` for longer and
longer before exiting accumulate only on the unstable set of `x`: the backward orbit of a limit is a
limit of pieces of orbits lying in the closed ball. -/
private theorem mem_unstableSet_of_tendsto
    (hbwd : ∀ w, (∀ t, t ≤ 0 → φ t w ∈ closedBall x r) → w ∈ unstableSet φ x)
    {v : ℕ → α} {s t : ℕ → ℝ} (hst : ∀ k, s k + k ≤ t k)
    (hball : ∀ k, ∀ τ ∈ Icc (s k) (t k), dist (φ τ (v k)) x ≤ r) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) {z : α} (hlim : Tendsto (fun k ↦ φ (t (ψ k)) (v (ψ k))) atTop (𝓝 z)) :
    z ∈ unstableSet φ x := by
  refine hbwd z fun τ hτ ↦ ?_
  have hτlim : Tendsto (fun k ↦ φ (τ + t (ψ k)) (v (ψ k))) atTop (𝓝 (φ τ z)) := by
    simpa only [Function.comp_def, φ.map_add] using ((φ.continuous_toFun τ).tendsto z).comp hlim
  refine isClosed_closedBall.mem_of_tendsto hτlim ?_
  filter_upwards [eventually_ge_atTop ⌈-τ⌉₊] with k hk
  have hkτ : -τ ≤ ψ k := (Nat.le_ceil _).trans (Nat.cast_le.2 (hk.trans (hψ.id_le k)))
  exact mem_closedBall.2 (hball _ _ ⟨by linarith [hst (ψ k)], by linarith⟩)

/-- **Orbits break between stable and unstable sets.** Let `r > 0` have a compact sphere about
`x`. Assume that every forward orbit trapped in `closedBall x r` converges to `x` in forward
time, and every trapped backward orbit converges to `x` in backward time. If points `u n`,
frequently outside the stable set of `x`, converge to a point `y` of that stable set, then along
a sequence of indices `n k → ∞` and of times `t k → +∞` the points `φ (t k) (u (n k))` converge
to a point `z` of the unstable set of `x` at distance exactly `r` from `x`.

The backward trapping hypothesis ensures that the limit `z` converges to `x` in backward time.
Only the sphere needs to be compact; the ambient space need not be proper. -/
theorem exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet (hr : 0 < r)
    (hcompact : IsCompact (sphere x r))
    (hfwd : ∀ w, (∀ t, 0 ≤ t → φ t w ∈ closedBall x r) → w ∈ stableSet φ x)
    (hbwd : ∀ w, (∀ t, t ≤ 0 → φ t w ∈ closedBall x r) → w ∈ unstableSet φ x)
    {y : α} (hy : y ∈ stableSet φ x) {u : ℕ → α} (hu : Tendsto u atTop (𝓝 y))
    (hux : ∃ᶠ n in atTop, u n ∉ stableSet φ x) :
    ∃ z ∈ unstableSet φ x, dist z x = r ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      Tendsto n atTop atTop ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ φ (t k) (u (n k))) atTop (𝓝 z) := by
  choose n hkn s t hs0 hst hdist hball using exists_exit hr hfwd hy hu hux
  -- The exit points lie on the compact sphere, so a subsequence of them converges.
  obtain ⟨z, hz, ψ, hψ, hlim⟩ :=
    hcompact.tendsto_subseq (x := fun k ↦ φ (t k) (u (n k)))
      fun k ↦ mem_sphere.2 (hdist k)
  have htk (k : ℕ) : (k : ℝ) ≤ t k := by linarith [hs0 k, hst k]
  exact ⟨z, mem_unstableSet_of_tendsto hbwd hst hball hψ hlim, mem_sphere.1 hz, n ∘ ψ, t ∘ ψ,
    tendsto_atTop_mono (fun k ↦ (hψ.id_le k).trans (hkn _)) tendsto_id,
    tendsto_atTop_mono (fun k ↦ (Nat.cast_le.2 (hψ.id_le k)).trans (htk _))
      tendsto_natCast_atTop_atTop, hlim⟩

/-- **Orbits break between unstable and stable sets.** The time reversal of
`Flow.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet`: if points `u n`, frequently
outside the unstable set of `x`, converge to a point of it, then along indices `n k → ∞` and times
`t k → -∞` the points `φ (t k) (u (n k))` converge to a point of the stable set of `x` at distance
`r` from `x`. -/
theorem exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet (hr : 0 < r)
    (hcompact : IsCompact (sphere x r))
    (hfwd : ∀ w, (∀ t, 0 ≤ t → φ t w ∈ closedBall x r) → w ∈ stableSet φ x)
    (hbwd : ∀ w, (∀ t, t ≤ 0 → φ t w ∈ closedBall x r) → w ∈ unstableSet φ x)
    {y : α} (hy : y ∈ unstableSet φ x) {u : ℕ → α} (hu : Tendsto u atTop (𝓝 y))
    (hux : ∃ᶠ n in atTop, u n ∉ unstableSet φ x) :
    ∃ z ∈ stableSet φ x, dist z x = r ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      Tendsto n atTop atTop ∧ Tendsto t atTop atBot ∧
        Tendsto (fun k ↦ φ (t k) (u (n k))) atTop (𝓝 z) := by
  obtain ⟨z, hz, hzr, n, t, hn, ht, hlim⟩ :=
    exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet (φ := φ.reverse) hr hcompact
      (fun w hw ↦ by
        rw [stableSet_reverse]
        exact hbwd w fun t ht ↦ by simpa using hw (-t) (neg_nonneg.2 ht))
      (fun w hw ↦ by
        rw [unstableSet_reverse]
        exact hfwd w fun t ht ↦ by simpa using hw (-t) (neg_nonpos.2 ht))
      (by rwa [stableSet_reverse]) hu (by simpa only [stableSet_reverse] using hux)
  rw [unstableSet_reverse] at hz
  exact ⟨z, hz, hzr, n, fun k ↦ -t k, hn, tendsto_neg_atTop_atBot.comp ht,
    by simpa only [_root_.Flow.reverse_apply] using hlim⟩

/-- **Long orbit segments break at their initial rest point.** Let `r > 0` have a compact sphere
about `x`, and assume that every backward orbit trapped in `closedBall x r` converges to `x` in
backward time. Let points `u n` converge to a point `y` of the stable set of `x`, and let times
`T n` tend to `+∞`. Then either the endpoints `φ (T n) (u n)` of the orbit segments frequently lie
in `closedBall x r`, or the segments leave the ball before their ends: along indices `n k → ∞`
and times `t k → +∞` with `t k ≤ T (n k)`, the points `φ (t k) (u (n k))` converge to a point `z`
of the unstable set of `x` at distance `r` from `x`.

Unlike `Flow.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet`, the points `u n` may lie
on the stable set of `x`, and no forward trapping is assumed: the orbit segments are cut off at
the times `T n`, so the exit points need not exist, and when they do they come before the ends. -/
theorem frequently_dist_le_or_exists_tendsto_mem_unstableSet (hr : 0 < r)
    (hcompact : IsCompact (sphere x r))
    (hbwd : ∀ w, (∀ t, t ≤ 0 → φ t w ∈ closedBall x r) → w ∈ unstableSet φ x)
    {y : α} (hy : y ∈ stableSet φ x) {u : ℕ → α} (hu : Tendsto u atTop (𝓝 y))
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    (∃ᶠ n in atTop, dist (φ (T n) (u n)) x ≤ r) ∨
      ∃ z ∈ unstableSet φ x, dist z x = r ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
        Tendsto n atTop atTop ∧ Tendsto t atTop atTop ∧ (∀ k, t k ≤ T (n k)) ∧
          Tendsto (fun k ↦ φ (t k) (u (n k))) atTop (𝓝 z) := by
  refine or_iff_not_imp_left.2 fun hin ↦ ?_
  have hout : ∀ᶠ n in atTop, r < dist (φ (T n) (u n)) x := by
    simpa only [not_frequently, not_le] using hin
  choose n hkn s t hs0 hst htT hdist hball using exists_exit_le hr hy hu hT hout
  -- The exit points lie on the compact sphere, so a subsequence of them converges.
  obtain ⟨z, hz, ψ, hψ, hlim⟩ :=
    hcompact.tendsto_subseq (x := fun k ↦ φ (t k) (u (n k)))
      fun k ↦ mem_sphere.2 (hdist k)
  have htk (k : ℕ) : (k : ℝ) ≤ t k := by linarith [hs0 k, hst k]
  exact ⟨z, mem_unstableSet_of_tendsto hbwd hst hball hψ hlim, mem_sphere.1 hz, n ∘ ψ, t ∘ ψ,
    tendsto_atTop_mono (fun k ↦ (hψ.id_le k).trans (hkn _)) tendsto_id,
    tendsto_atTop_mono (fun k ↦ (Nat.cast_le.2 (hψ.id_le k)).trans (htk _))
      tendsto_natCast_atTop_atTop, fun k ↦ htT (ψ k), hlim⟩

/-- **The closure of an invariant set continues from a stable to an unstable set.** If an invariant
set `S` is disjoint from the stable set of `x` but its closure meets that stable set, then its
closure also meets the unstable set of `x`, at distance exactly `r` from `x`, for every radius `r`
with compact sphere and the forward and backward trapping properties. -/
theorem exists_mem_closure_inter_unstableSet_of_mem_closure_inter_stableSet (hr : 0 < r)
    (hcompact : IsCompact (sphere x r))
    (hfwd : ∀ w, (∀ t, 0 ≤ t → φ t w ∈ closedBall x r) → w ∈ stableSet φ x)
    (hbwd : ∀ w, (∀ t, t ≤ 0 → φ t w ∈ closedBall x r) → w ∈ unstableSet φ x)
    {S : Set α} (hS : IsInvariant φ S) (hSx : Disjoint S (stableSet φ x)) {y : α}
    (hy : y ∈ closure S ∩ stableSet φ x) :
    ∃ z ∈ closure S ∩ unstableSet φ x, dist z x = r := by
  obtain ⟨u, huS, hu⟩ := mem_closure_iff_seq_limit.1 hy.1
  obtain ⟨z, hz, hzr, n, t, -, -, hlim⟩ :=
    exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet hr hcompact hfwd hbwd hy.2 hu
      (Frequently.of_forall fun n ↦ hSx.notMem_of_mem_left (huS n))
  exact ⟨z, ⟨mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ hS _ (huS _)), hz⟩, hzr⟩

/-- **The closure of an invariant set continues from an unstable to a stable set.** The time
reversal of
`Flow.exists_mem_closure_inter_unstableSet_of_mem_closure_inter_stableSet`. -/
theorem exists_mem_closure_inter_stableSet_of_mem_closure_inter_unstableSet (hr : 0 < r)
    (hcompact : IsCompact (sphere x r))
    (hfwd : ∀ w, (∀ t, 0 ≤ t → φ t w ∈ closedBall x r) → w ∈ stableSet φ x)
    (hbwd : ∀ w, (∀ t, t ≤ 0 → φ t w ∈ closedBall x r) → w ∈ unstableSet φ x)
    {S : Set α} (hS : IsInvariant φ S) (hSx : Disjoint S (unstableSet φ x)) {y : α}
    (hy : y ∈ closure S ∩ unstableSet φ x) :
    ∃ z ∈ closure S ∩ stableSet φ x, dist z x = r := by
  obtain ⟨u, huS, hu⟩ := mem_closure_iff_seq_limit.1 hy.1
  obtain ⟨z, hz, hzr, n, t, -, -, hlim⟩ :=
    exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet hr hcompact hfwd hbwd hy.2 hu
      (Frequently.of_forall fun n ↦ hSx.notMem_of_mem_left (huS n))
  exact ⟨z, ⟨mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ hS _ (huS _)), hz⟩, hzr⟩

end Flow

end
