/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
import TauCeti.MeasureTheory.Integral.SuperMeanValue

/-!
# Minimum and comparison principles for superharmonic functions

A superharmonic function attaining its minimum on a connected open set is constant there.
On an arbitrary open set, a lower bound on its lower limits at the frontier and at infinity
holds throughout the set. Both statements allow poles. Preconnectedness cannot be dropped
from the first: an open set satisfies the strong minimum principle exactly when it is
preconnected (`isPreconnected_iff_forall_isSuperharmonicOn_isMinOn_eqOn_const`).

For comparison with a continuous subharmonic function `u`, the difference `s - u` satisfies
the super-mean-value inequality along the radii supplied by `SubharmonicOn`. In particular,
a harmonic function on a ball can be compared with `s` using only boundary limits. We allow
the comparison set to be smaller than the domain of `s`, so the application to a ball needs
no separate verification of finiteness somewhere on the ball.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology

section Metric

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {μ : Measure E}
  {Ω : Set E} {s : E → EReal} {a : E}

variable [OpensMeasurableSpace E] [μ.IsOpenPosMeasure]

/-- **Strong minimum principle.** A superharmonic function attaining its minimum on a
preconnected open set is constant there. -/
theorem IsSuperharmonicOn.eqOn_const_of_isMinOn [IsLocallyFiniteMeasure μ]
    (hs : IsSuperharmonicOn s Ω μ)
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (ha : a ∈ Ω) (hmin : IsMinOn s Ω a) :
    EqOn s (Function.const E (s a)) Ω :=
  eqOn_const_of_ballMean_le_of_isMinOn hΩ hconn hs.lowerSemicontinuousOn
    (fun _ hx ↦ (hs.eventually_ballMean_le (hΩ.mem_nhds hx)).frequently) ha (hs.ne_bot a ha) hmin

variable [ProperSpace E] [IsFiniteMeasureOnCompacts μ]

/-- **Minimum principle.** A superharmonic function on an open set is bounded below by
any common lower bound for its lower limits along the domain at the frontier and, for an
unbounded domain, at infinity. In particular, nonnegative lower limits imply nonnegativity. -/
theorem IsSuperharmonicOn.le_of_le_liminf [PreconnectedSpace E] [NoncompactSpace E]
    (hs : IsSuperharmonicOn s Ω μ) (hΩ : IsOpen Ω) {c : EReal}
    (hbd : ∀ y ∈ frontier Ω, c ≤ liminf s (𝓝[Ω] y))
    (hinf : ¬ Bornology.IsBounded Ω → c ≤ liminf s (cocompact E ⊓ 𝓟 Ω)) :
    ∀ x ∈ Ω, c ≤ s x :=
  le_of_ballMean_le_of_le_liminf hΩ hs.lowerSemicontinuousOn hs.ne_bot
    (fun _ hx ↦ (hs.eventually_ballMean_le (hΩ.mem_nhds hx)).frequently) hbd hinf

end Metric

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {s : E → EReal} {Ω U : Set E}

private theorem SubharmonicOn.lowerSemicontinuousOn_and_frequently_ballMean_sub_le
    (hu : SubharmonicOn u U) (hs : IsSuperharmonicOn s Ω) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    LowerSemicontinuousOn (fun y ↦ s y - u y) U ∧
    ∀ x ∈ U, ∃ᶠ r in 𝓝[>] 0, ballMean (fun y ↦ s y - u y) x r ≤ s x - u x := by
  constructor
  · simp only [sub_eq_add_neg, ← EReal.coe_neg]
    exact (hs.lowerSemicontinuousOn.mono hsub).add'
      (continuous_coe_real_ereal.comp_continuousOn hu.continuousOn.neg).lowerSemicontinuousOn
      (fun _ _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
  intro x hx
  refine ((hu.frequently_le_setAverage x hx).and_eventually
    ((hs.eventually_ballMean_le (mem_of_superset (hU.mem_nhds hx) hsub)).and
      (nhdsWithin_le_nhds (eventually_closedBall_subset (hU.mem_nhds hx))))).mono ?_
  rintro r ⟨hu', hs', hr⟩
  rw [(hu.continuousOn.mono hr).ballMean_sub_coe]
  exact EReal.sub_le_sub hs' (EReal.coe_le_coe_iff.2 hu')

/-- **Comparison principle.** A continuous subharmonic function lies below a superharmonic
function if the lower limits of their difference are nonnegative at every boundary point
and, in the unbounded case, at infinity. -/
theorem SubharmonicOn.le_of_liminf_sub_nonneg [Nontrivial E] (hu : SubharmonicOn u U)
    (hs : IsSuperharmonicOn s Ω) (hU : IsOpen U) (hsub : U ⊆ Ω)
    (hbd : ∀ y ∈ frontier U, 0 ≤ liminf (fun z ↦ s z - u z) (𝓝[U] y))
    (hinf : ¬ Bornology.IsBounded U → 0 ≤ liminf (fun z ↦ s z - u z) (cocompact E ⊓ 𝓟 U)) :
    ∀ x ∈ U, (u x : EReal) ≤ s x := by
  obtain ⟨hlsc, hmean⟩ :=
    hu.lowerSemicontinuousOn_and_frequently_ballMean_sub_le hs hU hsub
  have hbot : ∀ x ∈ U, s x - u x ≠ ⊥ := by
    intro x hx
    simp [sub_eq_add_neg, EReal.add_eq_bot_iff, hs.ne_bot x (hsub hx)]
  intro x hx
  exact (EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).1
    (le_of_ballMean_le_of_le_liminf hU hlsc hbot hmean hbd hinf x hx)

/-- **Strong comparison principle.** If a continuous subharmonic minorant touches a
superharmonic function anywhere on a preconnected open set, they agree throughout it. -/
theorem SubharmonicOn.eqOn_of_le_of_eq (hu : SubharmonicOn u U)
    (hs : IsSuperharmonicOn s Ω) (hU : IsOpen U) (hsub : U ⊆ Ω) (hconn : IsPreconnected U)
    (hle : ∀ x ∈ U, (u x : EReal) ≤ s x) {a : E} (ha : a ∈ U) (heq : (u a : EReal) = s a) :
    EqOn (fun y ↦ (u y : EReal)) s U := by
  obtain ⟨hlsc, hmean⟩ :=
    hu.lowerSemicontinuousOn_and_frequently_ballMean_sub_le hs hU hsub
  have hzero : s a - u a = 0 := by rw [← heq, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  have hmin : IsMinOn (fun y ↦ s y - u y) U a := by
    intro x hx
    exact hzero.le.trans ((EReal.sub_nonneg (.inr (EReal.coe_ne_top _))
      (.inr (EReal.coe_ne_bot _))).2 (hle x hx))
  have hconst := eqOn_const_of_ballMean_le_of_isMinOn hU hconn hlsc hmean ha
    (hzero ▸ EReal.zero_ne_bot) hmin
  exact fun x hx ↦ le_antisymm (hle x hx) (EReal.sub_nonpos.1 ((hconst hx).trans hzero).le)

end Comparison

section Connectedness

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}

/-- The strong minimum principle characterizes preconnected open sets. If an open set is not
preconnected, the function equal to `1` on one of two separating open sets and to `0` on the
other is locally constant on it, hence harmonic, and it attains its minimum without being
constant. On two disjoint balls this is the function `0` on one and `1` on the other. -/
theorem isPreconnected_iff_forall_isSuperharmonicOn_isMinOn_eqOn_const (hΩ : IsOpen Ω) :
    IsPreconnected Ω ↔ ∀ s : E → EReal, IsSuperharmonicOn s Ω μ → ∀ a ∈ Ω,
      IsMinOn s Ω a → EqOn s (Function.const E (s a)) Ω := by
  refine ⟨fun hconn s hs a ha hmin ↦ hs.eqOn_const_of_isMinOn hΩ hconn ha hmin, fun h ↦ ?_⟩
  by_contra hnot
  simp only [IsPreconnected, not_forall, not_nonempty_iff_eq_empty] at hnot
  obtain ⟨u, v, hu, hv, hsub, ⟨a, haΩ, hau⟩, ⟨b, hbΩ, hbv⟩, huv⟩ := hnot
  have hnotv : ∀ y ∈ Ω ∩ u, y ∉ v := fun y hy hyv ↦
    (eq_empty_iff_forall_notMem.1 huv) y ⟨hy.1, hy.2, hyv⟩
  let f : E → ℝ := v.indicator 1
  have hf : HarmonicOnNhd f Ω := by
    intro x hx
    by_cases hxv : x ∈ v
    · refine (harmonicAt_congr_nhds (f₂ := fun _ ↦ (1 : ℝ)) ?_).2 (harmonicAt_const _)
      filter_upwards [hv.mem_nhds hxv] with y hy
      simp [f, hy]
    · have hxu : x ∈ Ω ∩ u := ⟨hx, (hsub hx).resolve_right hxv⟩
      refine (harmonicAt_congr_nhds (f₂ := fun _ ↦ (0 : ℝ)) ?_).2 (harmonicAt_const _)
      filter_upwards [(hΩ.inter hu).mem_nhds hxu] with y hy
      simp [f, hnotv y hy]
  have hs : IsSuperharmonicOn (fun x ↦ (f x : EReal)) Ω μ := hf.isSuperharmonicOn
  have hfa : f a = 0 := by simp [f, hnotv a ⟨haΩ, hau⟩]
  have hmin : IsMinOn (fun x ↦ (f x : EReal)) Ω a := fun x _ ↦
    EReal.coe_le_coe_iff.2 (hfa ▸ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hb := h _ hs a haΩ hmin hbΩ
  simp [f, hbv, hfa] at hb

end Connectedness

end TauCeti
