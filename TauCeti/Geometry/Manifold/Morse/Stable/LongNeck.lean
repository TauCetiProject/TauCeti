/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Breaking
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Dynamics.Flow.Breaking

/-!
# Limits of long orbit segments of an adapted pseudo-gradient

Let `f` be a Morse function on a compact boundaryless manifold `M`, and `X` a pseudo-gradient field
adapted to `f`, with flow `φ`. This file describes the limits of orbit segments of `φ` whose
lengths tend to `+∞`: if `yₙ → y₀`, `Tₙ → +∞` and the endpoints `φ_{Tₙ}(yₙ) → z₀`, then a chain of
trajectories of `X` runs from the forward limit `a` of `y₀` to the backward limit `b` of `z₀`
(`TauCeti.IsAdaptedPseudoGradient.reflTransGen_of_tendsto_flow`). This locates the critical points
at which the segments break in the limit; the convergence of the segments themselves to a broken
configuration along such a chain is not proved here.

Such segments are the long necks of the composition of continuations. The composite of two
continuations along diffeomorphisms `Φ` and `Ψ` of `M` is compared with the continuation along
`Ψ ∘ φ_T ∘ Φ` for a large time `T`, whose solutions are points `y = Φ x` with `x` on an unstable
manifold of the first end and `Ψ (φ_T y)` on a stable manifold of the last one. For solutions at
times `Tₙ → +∞` whose points `yₙ` and `φ_{Tₙ}(yₙ)` converge, the forward limit of `y₀ = lim yₙ`
and the backward limit of `z₀ = lim φ_{Tₙ}(yₙ)` are joined by a chain of trajectories. Under the
Morse–Smale condition the Morse index strictly decreases along every nonconstant chain
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.manifoldMorseIndex_le_of_tendsto_flow`), so when the
index of `a` is at most that of `b`, the chain is constant: `a = b`, with `y₀ ∈ W^s(a)` and
`z₀ ∈ W^u(a)`, the two halves of a configuration broken once, at `a`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eq_of_tendsto_flow_of_manifoldMorseIndex_le`).

The proof breaks the segments at `a` (`Flow.frequently_dist_le_or_exists_tendsto_mem_unstableSet`):
either their ends frequently stay near `a`, which forces `z₀ = a`, or they leave a small ball about
`a` before their ends, at exit points converging to a point `w ≠ a` of `W^u(a)`. In the second case
the remaining lengths either stay bounded along a subsequence, so that `z₀` lies on the orbit of `w`
and `b = a`, or tend to `+∞`, and the argument repeats from `w`, whose forward limit lies strictly
below `a`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `frequently_mem_or_exists_tendsto_mem_unstableSet`: orbit segments of lengths tending to `+∞`,
  starting near a point of `W^s(x)`, either frequently end near `x`, or leave a neighbourhood of `x`
  before their ends at points converging to a point of `W^u(x)` other than `x`.
* `reflTransGen_of_tendsto_flow`: the limits of the starting points and of the endpoints of such
  segments are joined, through their forward and backward limits, by a chain of trajectories.
* `IsMorseSmale.manifoldMorseIndex_le_of_tendsto_flow`: under the Morse–Smale condition the Morse
  index of the backward limit of the endpoints is at most that of the forward limit of the starting
  points.
* `IsMorseSmale.eq_of_tendsto_flow_of_manifoldMorseIndex_le`: if moreover the index of the forward
  limit is at most that of the backward limit, the two coincide.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (composition of continuation maps).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (compactness of spaces of trajectories).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {x : M}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)
include hX

/-- **Long orbit segments break at their initial critical point.** Let `u n` converge to a point
`y` of the stable manifold `W^s(x)`, and let times `T n` tend to `+∞`. For every neighbourhood `U`
of `x`, either the endpoints `flow (T n) (u n)` frequently lie in `U`, or the segments leave `U`
before their ends: along indices `n k → ∞` and times `t k → +∞` with `t k ≤ T (n k)`, the points
`flow (t k) (u (n k))` converge to a point of the unstable manifold `W^u(x)` other than `x`. -/
theorem frequently_mem_or_exists_tendsto_mem_unstableSet (hf : IsMorse 𝓘(ℝ, E) f) {y : M}
    (hy : y ∈ hX.flow.stableSet x) {u : ℕ → M} (hu : Tendsto u atTop (𝓝 y)) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) {U : Set M} (hU : U ∈ 𝓝 x) :
    (∃ᶠ n in atTop, hX.flow (T n) (u n) ∈ U) ∨
      ∃ z ∈ hX.flow.unstableSet x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
        Tendsto n atTop atTop ∧ Tendsto t atTop atTop ∧ (∀ k, t k ≤ T (n k)) ∧
          Tendsto (fun k ↦ hX.flow (t k) (u (n k))) atTop (𝓝 z) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  -- A radius `r` whose closed ball lies in `U` and contains no other critical point.
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hf.eventually_eq_of_mem_criticalPoints x)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  set r := min (ε / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hδ)
  have hrU : Metric.closedBall x r ⊆ U := fun z hz ↦
    hδU (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ)) hz)
  have hK : ∀ z ∈ Metric.closedBall x r, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 → z = x := fun z hz hz0 ↦
    hball (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε)) hz)
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 hz0)
  refine (Flow.frequently_dist_le_or_exists_tendsto_mem_unstableSet hr
    Metric.isClosed_sphere.isCompact
    (fun w ↦ hX.mem_unstableSet_of_forall_mem Metric.isClosed_closedBall hK) hy hu hT).imp
    (fun h ↦ h.mono fun n hn ↦ hrU (Metric.mem_closedBall.2 hn)) ?_
  rintro ⟨z, hz, hzr, n, t, hn, ht, htT, hlim⟩
  refine ⟨z, hz, fun h ↦ ?_, n, t, hn, ht, htT, hlim⟩
  rw [h, dist_self] at hzr
  exact hr.ne hzr

omit hX in
/-- **Long orbit segments converge to chains of trajectories.** Let `y n` converge to a point `y₀`
of the stable manifold `W^s(a)`, let times `T n` tend to `+∞`, and let the endpoints
`flow (T n) (y n)` converge to a point `z₀` of the unstable manifold `W^u(b)`. Then a chain of
trajectories runs from `a` to `b`. -/
theorem reflTransGen_of_tendsto_flow {hX : IsAdaptedPseudoGradient f X}
    (hf : IsMorse 𝓘(ℝ, E) f) {a b y₀ z₀ : M} (hy₀ : y₀ ∈ hX.flow.stableSet a)
    (hz₀ : z₀ ∈ hX.flow.unstableSet b) {y : ℕ → M} {T : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 y₀))
    (hT : Tendsto T atTop atTop) (hz : Tendsto (fun n ↦ hX.flow (T n) (y n)) atTop (𝓝 z₀)) :
    Relation.ReflTransGen hX.FlowsTo a b := by
  -- Break the segments at `a` and continue from the next critical point `c`, with `f c < f a`;
  -- induct on the number of critical points with value below `f a`.
  induction hm : {c ∈ criticalPoints 𝓘(ℝ, E) f | f c < f a}.ncard
    using Nat.strong_induction_on generalizing a y₀ y T with
  | _ m ih =>
    rcases eq_or_ne a b with rfl | hab
    · exact .refl
    -- The ends do not converge to `a`, which is a rest point and the backward limit of `z₀ = a`.
    have hza : z₀ ≠ a := by
      rintro rfl
      have hlim := Flow.mem_unstableSet.1 hz₀
      simp only [hX.flow_apply_of_mfderiv_eq_zero (hX.mfderiv_eq_zero_of_mem_stableSet hy₀)]
        at hlim
      exact hab (tendsto_nhds_unique tendsto_const_nhds hlim)
    obtain ⟨U, V, hUo, hVo, haU, hzV, hUV⟩ := t2_separation hza.symm
    rcases hX.frequently_mem_or_exists_tendsto_mem_unstableSet hf hy₀ hy hT (hUo.mem_nhds haU)
      with hfreq | ⟨w, hwa, hwne, n, t, hn, -, htT, hw⟩
    · obtain ⟨k, hkU, hkV⟩ := (hfreq.and_eventually (hz.eventually (hVo.mem_nhds hzV))).exists
      exact (hUV.ne_of_mem hkU hkV rfl).elim
    -- The segments leave near `a` at points converging to `w ∈ W^u(a)`, which flows to `c`.
    obtain ⟨c, hc, hwc⟩ := hX.exists_tendsto_atTop w
    have hwc : w ∈ hX.flow.stableSet c := Flow.mem_stableSet.2 hwc
    have hac : a ≠ c := by
      rintro rfl
      exact hwne (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hwa, hwc⟩)
    have hwIoo := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hac ⟨hwa, hwc⟩
    -- The remaining lengths `d k` of the segments after their exit points.
    set d : ℕ → ℝ := fun k ↦ T (n k) - t k
    have hzk : Tendsto (fun k ↦ hX.flow (d k) (hX.flow (t k) (y (n k)))) atTop (𝓝 z₀) := by
      refine (hz.comp hn).congr fun k ↦ ?_
      simp only [Function.comp_apply, d, ← hX.flow.map_add, sub_add_cancel]
    -- They tend to `+∞`: otherwise `z₀` would lie on the orbit of `w`, in `W^u(a)`, and `b = a`.
    have hd : Tendsto d atTop atTop := by
      refine (hX.flow.tendsto_abs_atTop_of_forall_apply_ne (fun σ hσ ↦ hab ?_) hw hzk).congr
        fun k ↦ abs_of_nonneg (sub_nonneg.2 (htT k))
      have hza' : z₀ ∈ hX.flow.unstableSet a := hσ ▸ (Flow.apply_mem_unstableSet_iff _ σ).2 hwa
      exact tendsto_nhds_unique (Flow.mem_unstableSet.1 hza') (Flow.mem_unstableSet.1 hz₀)
    -- So the segments from the exit points converge to a chain from `c`, below `a`.
    have hlt : {c' ∈ criticalPoints 𝓘(ℝ, E) f | f c' < f c}.ncard < m := by
      rw [← hm]
      refine ncard_lt_ncard ((ssubset_iff_of_subset fun c' hc' ↦ ?_).2 ?_)
        (hf.finite_criticalPoints.subset (sep_subset _ _))
      · exact ⟨hc'.1, hc'.2.trans (hwIoo.1.trans hwIoo.2)⟩
      · exact ⟨c, ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 hc, hwIoo.1.trans hwIoo.2⟩,
          fun hc' ↦ lt_irrefl _ hc'.2⟩
    exact .head (flowsTo_iff.2 ⟨w, hwa, hwc⟩) (ih _ hlt hwc hw hd hzk rfl)

omit hX in
/-- **The Morse index does not increase along long orbit segments.** Under the Morse–Smale
condition, let `y n` converge to a point of `W^s(a)`, let `T n → +∞`, and let `flow (T n) (y n)`
converge to a point of `W^u(b)`. Then `ind b ≤ ind a`. -/
theorem IsMorseSmale.manifoldMorseIndex_le_of_tendsto_flow {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {a b y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX.flow.stableSet a) (hz₀ : z₀ ∈ hX.flow.unstableSet b) {y : ℕ → M}
    {T : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 y₀)) (hT : Tendsto T atTop atTop)
    (hz : Tendsto (fun n ↦ hX.flow (T n) (y n)) atTop (𝓝 z₀)) :
    manifoldMorseIndex 𝓘(ℝ, E) f b ≤ manifoldMorseIndex 𝓘(ℝ, E) f a := by
  rcases eq_or_ne b a with rfl | hba
  · exact le_rfl
  · exact (h.manifoldMorseIndex_lt_of_reflTransGen hf
      (reflTransGen_of_tendsto_flow hf hy₀ hz₀ hy hT hz) hba).le

omit hX in
/-- **Long orbit segments between critical points of the same index break once.** Under the
Morse–Smale condition, let `y n` converge to a point of `W^s(a)`, let `T n → +∞`, and let
`flow (T n) (y n)` converge to a point of `W^u(b)`. If `ind a ≤ ind b`, then `a = b`: the segments
converge to the configuration broken at the single critical point `a`. -/
theorem IsMorseSmale.eq_of_tendsto_flow_of_manifoldMorseIndex_le
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    {a b y₀ z₀ : M} (hy₀ : y₀ ∈ hX.flow.stableSet a) (hz₀ : z₀ ∈ hX.flow.unstableSet b)
    {y : ℕ → M} {T : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 y₀)) (hT : Tendsto T atTop atTop)
    (hz : Tendsto (fun n ↦ hX.flow (T n) (y n)) atTop (𝓝 z₀))
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f a ≤ manifoldMorseIndex 𝓘(ℝ, E) f b) : a = b := by
  by_contra hne
  exact (h.manifoldMorseIndex_lt_of_reflTransGen hf
    (reflTransGen_of_tendsto_flow hf hy₀ hz₀ hy hT hz) (Ne.symm hne)).not_ge hab

end IsAdaptedPseudoGradient

end TauCeti
