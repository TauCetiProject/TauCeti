/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Order.Filter.Extr
public import TauCeti.Topology.Semicontinuity.GammaConvergence
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Analysis.Normed.Module.DiamFrontier

/-!
# Quasiconvex and quasiconcave functions

A function quasiconvex on `s` is bounded on each segment between two points of `s` by the larger
of its values at the endpoints (`QuasiconvexOn.le_max_of_mem_segment`), and in a linearly ordered
field likewise on each interval `[x, z]` with `x, z ∈ s` (`QuasiconvexOn.le_max_of_mem_Icc`).
These are the quasiconvex counterparts of Mathlib's `ConvexOn.le_max_of_mem_segment` and
`ConvexOn.le_max_of_mem_Icc`.

A function quasiconvex on the closure of a bounded set in a nontrivial real normed space is at most
`c` there as soon as it is at most `c` on the frontier (`QuasiconvexOn.le_of_forall_frontier_le`).
For a convex function, apply this to `ConvexOn.quasiconvexOn`.

On the nonnegative half of a symmetric domain in a linearly ordered field, an even quasiconvex
function is nondecreasing (`QuasiconvexOn.monotoneOn_of_even`) and an even quasiconcave function is
nonincreasing (`QuasiconcaveOn.antitoneOn_of_even`).

For a codirected target, quasiconcavity forces the domain to be convex, so it fails on every
finite set with at least two points (`Set.Nontrivial.not_quasiconcaveOn_of_finite`). The feasible
maximizers of a quasiconcave payoff form a convex set (`QuasiconcaveOn.convex_argmaxCorr`).

On a proper normed space, quasiconvexity replaces equicoercivity in the convergence of
minimizers (`TauCeti.TendstoGamma.tendsto_of_limsup_le`). If quasiconvex functions `F n` Γ-converge
to `f`, and `f` has a strict minimizer `x`, then every sequence of points `p n` with
`limsup F n (p n) ≤ f x`, in particular every sequence of minimizers of the `F n`, converges to `x`:
if `p n` stayed away from `x`, the segments from a recovery sequence of `x` to `p n` would meet a
fixed sphere around `x`, where quasiconvexity keeps the values of `F n` low, and a cluster point on
the sphere would contradict the strict minimality of `x`.
-/

public section

/-- A quasiconvex function is bounded on a segment by the larger of its values at the
endpoints. -/
theorem QuasiconvexOn.le_max_of_mem_segment {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β] {s : Set E} {f : E → β} {x y z : E}
    (hf : QuasiconvexOn 𝕜 s f) (hx : x ∈ s) (hz : z ∈ s) (hy : y ∈ segment 𝕜 x z) :
    f y ≤ max (f x) (f z) :=
  ((hf (max (f x) (f z))).segment_subset ⟨hx, le_max_left _ _⟩ ⟨hz, le_max_right _ _⟩ hy).2

/-- A function quasiconvex on a set `s` of a linearly ordered field is bounded on an interval
`[x, z]` with `x, z ∈ s` by the larger of its values at the endpoints. -/
theorem QuasiconvexOn.le_max_of_mem_Icc {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [LinearOrder β] {s : Set 𝕜} {f : 𝕜 → β} {x y z : 𝕜}
    (hf : QuasiconvexOn 𝕜 s f) (hx : x ∈ s) (hz : z ∈ s) (hy : y ∈ Set.Icc x z) :
    f y ≤ max (f x) (f z) :=
  hf.le_max_of_mem_segment hx hz (Icc_subset_segment hy)

/-- An even function quasiconvex on a symmetric subset of a linearly ordered field is nondecreasing
on the nonnegative part of that set. -/
theorem QuasiconvexOn.monotoneOn_of_even {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Preorder β] {s : Set 𝕜} {f : 𝕜 → β} (hf : QuasiconvexOn 𝕜 s f)
    (hs : ∀ x ∈ s, -x ∈ s) (heven : ∀ x ∈ s, f (-x) = f x) : MonotoneOn f (s ∩ Set.Ici 0) :=
  fun _ hx y hy hxy ↦ ((hf (f y)).segment_subset ⟨hs y hy.1, (heven y hy.1).le⟩ ⟨hy.1, le_rfl⟩
    (Icc_subset_segment ⟨(neg_nonpos.2 hy.2).trans hx.2, hxy⟩)).2

/-- An even function quasiconcave on a symmetric subset of a linearly ordered field is nonincreasing
on the nonnegative part of that set. -/
theorem QuasiconcaveOn.antitoneOn_of_even {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Preorder β] {s : Set 𝕜} {f : 𝕜 → β} (hf : QuasiconcaveOn 𝕜 s f)
    (hs : ∀ x ∈ s, -x ∈ s) (heven : ∀ x ∈ s, f (-x) = f x) : AntitoneOn f (s ∩ Set.Ici 0) :=
  QuasiconvexOn.monotoneOn_of_even (β := βᵒᵈ) hf hs heven

/-- **The maximum principle for quasiconvex functions.** On the closure of a bounded subset of a
nontrivial real normed space, a quasiconvex function is at most any bound of its values on the
frontier. No continuity is assumed. -/
theorem QuasiconvexOn.le_of_forall_frontier_le {E β : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [LE β] {s : Set E} {f : E → β} {c : β}
    (hf : QuasiconvexOn ℝ (closure s) f) (hs : Bornology.IsBounded s)
    (h : ∀ z ∈ frontier s, f z ≤ c) {x : E} (hx : x ∈ closure s) : f x ≤ c := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  -- The line through `x` with direction `v` meets the frontier on both sides of `x`.
  have key (w : E) (hw : w ≠ 0) : ∃ t : ℝ, 0 ≤ t ∧ x + t • w ∈ {y ∈ closure s | f y ≤ c} := by
    obtain ⟨t, ht, hz⟩ := hs.closure.exists_add_smul_mem_frontier hx hw
    have hz' := frontier_closure_subset hz
    exact ⟨t, ht, frontier_subset_closure hz', h _ hz'⟩
  obtain ⟨a, ha, hya⟩ := key v hv
  obtain ⟨b, hb, hyb⟩ := key (-v) (neg_ne_zero.2 hv)
  refine ((hf c).segment_subset hya hyb (mem_segment_iff_sameRay.2 ?_)).2
  simpa using ((SameRay.refl v).nonneg_smul_left ha).nonneg_smul_right hb

/-- The feasible maximizers of a payoff that is quasiconcave on the feasible set form a convex
set. -/
theorem QuasiconcaveOn.convex_argmaxCorr {α 𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [Preorder β] {φ : α → Set E} {f : α → E → β} {x : α}
    (hf : QuasiconcaveOn 𝕜 (φ x) (f x)) : Convex 𝕜 (TauCeti.argmaxCorr φ f x) := by
  rw [TauCeti.argmaxCorr_def]
  intro y hy z hz a b ha hb hab
  -- The combination lies in the superlevel set at the payoff of each feasible point.
  have h (t : E) (ht : t ∈ φ x) := hf _ ⟨hy.1, hy.2 t ht⟩ ⟨hz.1, hz.2 t ht⟩ ha hb hab
  exact ⟨(h y hy.1).1, fun t ht ↦ (h t ht).2⟩

/-- No function into a codirected order is quasiconcave on a finite set with at least two points
of a vector space. -/
theorem Set.Nontrivial.not_quasiconcaveOn_of_finite {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [LE β] [IsCodirectedOrder β]
    {s : Set E} (hs : s.Nontrivial) (hfin : s.Finite) (f : E → β) : ¬ QuasiconcaveOn 𝕜 s f :=
  fun hf ↦ hf.convex.infinite_of_nontrivial hs hfin

section GammaConvergence

open Filter Metric Set Topology

namespace TauCeti

/-- **Convergence of almost minimizers without equicoercivity.** On a proper normed space let
eventually quasiconvex functions `F n` Γ-converge to `f`, and let `x` be a strict minimizer of `f`.
Then points `p n` with `limsup F n (p n) ≤ f x` converge to `x`. -/
theorem TendstoGamma.tendsto_of_limsup_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : ℕ → E → EReal} {f : E → EReal} (h : TendstoGamma F f)
    (hF : ∀ᶠ n in atTop, QuasiconvexOn ℝ univ (F n)) {x : E} (hx : ∀ y, y ≠ x → f x < f y)
    {p : ℕ → E} (hp : limsup (fun n ↦ F n (p n)) atTop ≤ f x) : Tendsto p atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  by_contra hfar
  rw [not_eventually] at hfar
  obtain ⟨u, hu, hle⟩ := h.exists_tendsto_limsup_le x
  -- Infinitely often the segment from `u n` to `p n` meets the sphere around `x` of radius `ε`.
  have hsphere : ∃ᶠ n in atTop, ∃ q ∈ sphere x ε, F n q ≤ max (F n (u n)) (F n (p n)) := by
    refine (hfar.and_eventually (hF.and (hu.eventually (ball_mem_nhds x hε)))).mono ?_
    rintro n ⟨hpn, hFn, hun⟩
    obtain ⟨q, hq, hqε⟩ := (convex_segment (𝕜 := ℝ) (u n) (p n)).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (continuous_id.dist continuous_const).continuousOn
      ⟨(mem_ball.1 hun).le, not_lt.1 hpn⟩
    exact ⟨q, hqε, hFn.le_max_of_mem_segment (mem_univ _) (mem_univ _) hq⟩
  obtain ⟨φ, hφ, hφq⟩ := extraction_of_frequently_atTop hsphere
  choose q hq hqle using hφq
  obtain ⟨q₀, hq₀, ψ, hψ, hψq⟩ := (isCompact_sphere x ε).tendsto_subseq hq
  have hlt : f x < f q₀ := hx q₀ fun h₀ ↦ by simp [h₀, hε.ne] at hq₀
  obtain ⟨c, hxc, hcq⟩ := exists_between hlt
  -- Along the subsequence the values at the points of the sphere are below `c < f q₀`.
  have hlow : ∀ᶠ n in atTop, max (F n (u n)) (F n (p n)) < c :=
    ((eventually_lt_of_limsup_lt (hle.trans_lt hxc)).and
      (eventually_lt_of_limsup_lt (hp.trans_lt hxc))).mono fun _ hn ↦ max_lt hn.1 hn.2
  have hφψ := (hφ.comp hψ).tendsto_atTop
  refine hcq.not_ge (((h.comp hφψ).le_liminf hψq).trans ?_)
  exact (liminf_le_liminf ((hφψ.eventually hlow).mono fun k hk ↦
    (hqle (ψ k)).trans hk.le)).trans_eq (liminf_const c)

end TauCeti

end GammaConvergence
