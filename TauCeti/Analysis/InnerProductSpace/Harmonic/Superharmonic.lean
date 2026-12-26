/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.MeasureTheory.Integral.Average.Ball
public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.Topology.Semicontinuity.Regularization
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.Instances.EReal.Affine
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Superharmonic functions and their envelopes

A superharmonic function can have poles of value `⊤`. We use `EReal` and test the mean
inequality against continuous minorants on closed balls. This avoids any integrability
assumption on the function. The requirement that each connected component contain a finite
point rules out entire components of poles.

* `IsSuperharmonicOn.tendsto_ballMean` recovers the function pointwise from its ball means,
  including at poles.
* `IsSuperharmonicOn.exists_forall_coe_le` and
  `IsSuperharmonicOn.lowerSemicontinuous_toENNReal_sub`: a superharmonic function is bounded below
  by a real constant on each compact subset of its domain, and its excess `(s - a)⁺` over a real
  level is lower semicontinuous on each subset of its domain.
* `IsSuperharmonicOn.le_of_ae_le` and `IsSuperharmonicOn.eqOn_of_ae_eq`: on an open set, a
  superharmonic function is determined by its almost-everywhere class. It dominates at every
  point each lower semicontinuous function that it dominates almost everywhere, so two
  superharmonic functions equal almost everywhere are equal.
* `IsSuperharmonicOn.inf` and `IsSuperharmonicOn.iSup_of_directed` give stability under
  minima and increasing limits, with the component condition imposed on the limit.
* `IsSuperharmonicOn.comp_add_smul`: for Haar measure on a finite-dimensional real normed
  space, superharmonicity is invariant under the homotheties `y ↦ c + t • y`, `t ≠ 0`.
* `IsSuperharmonicOn.lscRegularization_iInf` gives the superharmonic lower envelope of a
  nonempty family locally uniformly bounded below. This is the operation used in balayage,
  where the raw infimum may fail to be lower semicontinuous.
* `IsSuperharmonicOn.locallyIntegrableOn` and `IsSuperharmonicOn.ae_ne_top`: on an open set a
  superharmonic function has locally integrable real part and its poles form a null set, so it is
  finite somewhere in every nonempty open subset (`IsSuperharmonicOn.exists_mem_ne_top_of_isOpen`).
  Consequently its ball means are ordinary Lebesgue averages
  (`IsSuperharmonicOn.ballMean_eq_setAverage_toReal`) and its extended-real integrals over balls
  are Lebesgue integrals of its real part
  (`IsSuperharmonicOn.erealIntegral_ball_eq_setIntegral_toReal`). It satisfies the
  super-mean-value inequality for those averages (`IsSuperharmonicOn.setAverage_toReal_le`), and
  its real part satisfies it at almost every point (`IsSuperharmonicOn.ae_setAverage_toReal_le`).
  Since these averages add, the sum of two superharmonic functions on an open set is superharmonic
  (`IsSuperharmonicOn.add`).
* `IsSuperharmonicOn.mono`: superharmonicity on an open set passes to every open subset, because
  the poles are too few to fill a connected component of the subset.
* `IsSuperharmonicOn.sub_harmonicOnNhd`: subtracting a harmonic function preserves
  superharmonicity, by the mean-value property of the harmonic function.
* `IsOpen.not_isSuperharmonicOn_indicator_top` shows that the function equal to `⊤` on an open
  set and to `0` off it is not superharmonic near the frontier of that set, because ball means do
  not discard poles.

The definition and the order operations make sense for general metric measure spaces.
For lower envelopes we use translation invariance of Haar measure to move ball means
between nearby centres.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology InnerProductSpace

section Metric

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {μ : Measure E}
  {Ω : Set E} {s t : E → EReal} {x : E} {r : ℝ}

/-- An extended-real superharmonic function on `Ω` is lower semicontinuous, never `⊥`,
dominates its ball means, and is finite somewhere on each connected component of `Ω`.
The measure defaults to volume. -/
structure IsSuperharmonicOn (s : E → EReal) (Ω : Set E) (μ : Measure E := by volume_tac) :
    Prop where
  /-- Lower semicontinuity relative to the domain. -/
  lowerSemicontinuousOn : LowerSemicontinuousOn s Ω
  /-- Negative infinity is excluded. -/
  ne_bot : ∀ x ∈ Ω, s x ≠ ⊥
  /-- The super-mean-value inequality on every closed ball in the domain. -/
  ballMean_le : ∀ ⦃x : E⦄ ⦃r : ℝ⦄, 0 < r → closedBall x r ⊆ Ω → ballMean s x r μ ≤ s x
  /-- No component consists entirely of poles. -/
  exists_ne_top : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, s y ≠ ⊤

/-- The super-mean-value inequality in terms of individual continuous tests. -/
theorem IsSuperharmonicOn.setAverage_le (hs : IsSuperharmonicOn s Ω μ) (hr : 0 < r)
    (hsub : closedBall x r ⊆ Ω) (φ : C(E, ℝ))
    (hφ : ∀ y ∈ closedBall x r, (φ y : EReal) ≤ s y) :
    ((⨍ y in ball x r, φ y ∂μ : ℝ) : EReal) ≤ s x :=
  (φ.setAverage_le_ballMean hφ).trans (hs.ballMean_le hr hsub)

/-- A characterization of superharmonicity using only ordinary averages of continuous
test functions, without computing any extended-real means. -/
theorem isSuperharmonicOn_iff :
    IsSuperharmonicOn s Ω μ ↔ LowerSemicontinuousOn s Ω ∧ (∀ x ∈ Ω, s x ≠ ⊥) ∧
      (∀ ⦃x : E⦄ ⦃r : ℝ⦄, 0 < r → closedBall x r ⊆ Ω → ∀ φ : C(E, ℝ),
        (∀ y ∈ closedBall x r, (φ y : EReal) ≤ s y) →
          ((⨍ y in ball x r, φ y ∂μ : ℝ) : EReal) ≤ s x) ∧
      ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, s y ≠ ⊤ := by
  refine ⟨fun hs ↦ ⟨hs.lowerSemicontinuousOn, hs.ne_bot, fun _ _ ↦ hs.setAverage_le,
    hs.exists_ne_top⟩, ?_⟩
  rintro ⟨hc, hb, hmean, hfin⟩
  exact ⟨hc, hb, fun _ _ hr hsub ↦ ballMean_le (hmean hr hsub), hfin⟩

/-- Only the values on the domain affect superharmonicity. -/
theorem IsSuperharmonicOn.congr (hs : IsSuperharmonicOn s Ω μ) (h : EqOn s t Ω) :
    IsSuperharmonicOn t Ω μ where
  lowerSemicontinuousOn x hx :=
    (hs.lowerSemicontinuousOn.lowerSemicontinuousWithinAt hx).congr_of_eventuallyEq hx
      (h.eventuallyEq_nhdsWithin)
  ne_bot x hx := (h hx) ▸ hs.ne_bot x hx
  ballMean_le x r hr hsub := by
    rw [← h (hsub (mem_closedBall_self hr.le))]
    exact (ballMean_mono fun _ hy ↦ (h (hsub hy)).ge).trans (hs.ballMean_le hr hsub)
  exists_ne_top x hx := by
    obtain ⟨y, hy, hfin⟩ := hs.exists_ne_top x hx
    exact ⟨y, hy, (h (connectedComponentIn_subset Ω x hy)) ▸ hfin⟩

/-- Restriction to a connected component preserves superharmonicity. -/
theorem IsSuperharmonicOn.restrict_connectedComponentIn (hs : IsSuperharmonicOn s Ω μ) (x : E) :
    IsSuperharmonicOn s (connectedComponentIn Ω x) μ where
  lowerSemicontinuousOn := hs.lowerSemicontinuousOn.mono (connectedComponentIn_subset Ω x)
  ne_bot _ hy := hs.ne_bot _ (connectedComponentIn_subset Ω x hy)
  ballMean_le _ _ hr hsub := hs.ballMean_le hr (hsub.trans (connectedComponentIn_subset Ω x))
  exists_ne_top y hy := by
    rw [isPreconnected_connectedComponentIn.connectedComponentIn hy, connectedComponentIn_eq hy]
    exact hs.exists_ne_top y (connectedComponentIn_subset Ω x hy)

/-- The pointwise minimum of two superharmonic functions is superharmonic. -/
theorem IsSuperharmonicOn.inf (hs : IsSuperharmonicOn s Ω μ) (ht : IsSuperharmonicOn t Ω μ) :
    IsSuperharmonicOn (s ⊓ t) Ω μ where
  lowerSemicontinuousOn := hs.lowerSemicontinuousOn.inf ht.lowerSemicontinuousOn
  ne_bot x hx := (lt_min (bot_lt_iff_ne_bot.2 (hs.ne_bot x hx))
    (bot_lt_iff_ne_bot.2 (ht.ne_bot x hx))).ne'
  ballMean_le _ _ hr hsub := le_inf
    ((ballMean_mono fun _ _ ↦ inf_le_left).trans (hs.ballMean_le hr hsub))
    ((ballMean_mono fun _ _ ↦ inf_le_right).trans (ht.ballMean_le hr hsub))
  exists_ne_top x hx := by
    obtain ⟨y, hy, hfin⟩ := hs.exists_ne_top x hx
    exact ⟨y, hy, ne_top_of_le_ne_top hfin inf_le_left⟩

/-- At an interior point the super-mean-value inequality holds for all sufficiently
small positive radii. -/
theorem IsSuperharmonicOn.eventually_ballMean_le (hs : IsSuperharmonicOn s Ω μ)
    (hx : Ω ∈ 𝓝 x) : ∀ᶠ r in 𝓝[>] 0, ballMean s x r μ ≤ s x := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_closedBall_subset hx)]
    with r hr hsub
  exact hs.ballMean_le hr hsub

/-- On a compact subset of its domain, a superharmonic function has a real lower bound. -/
theorem IsSuperharmonicOn.exists_forall_coe_le (hs : IsSuperharmonicOn s Ω μ) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∃ a : ℝ, ∀ z ∈ K, (a : EReal) ≤ s z :=
  (hs.lowerSemicontinuousOn.mono hKΩ).exists_forall_coe_le hK fun z hz ↦ hs.ne_bot z (hKΩ hz)

/-- On a subset of its domain, the excess `(s - a)⁺` of a superharmonic function over a real
level is lower semicontinuous. -/
theorem IsSuperharmonicOn.lowerSemicontinuous_toENNReal_sub (hs : IsSuperharmonicOn s Ω μ)
    {K : Set E} (hKΩ : K ⊆ Ω) (a : ℝ) : LowerSemicontinuous fun z : K ↦ (s z - a).toENNReal := by
  have hsub : LowerSemicontinuous fun z : K ↦ s z - a := by
    simp only [sub_eq_add_neg, ← EReal.coe_neg]
    exact (lowerSemicontinuous_restrict_iff.2 (hs.lowerSemicontinuousOn.mono hKΩ)).add'
      lowerSemicontinuous_const
      fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  exact hsub.ereal_toENNReal

variable [ProperSpace E] [IsFiniteMeasureOnCompacts μ]

/-- Shrinking balls recover the value at any interior point, even when it is infinite. -/
theorem IsSuperharmonicOn.tendsto_ballMean [μ.IsOpenPosMeasure]
    (hs : IsSuperharmonicOn s Ω μ) (hx : Ω ∈ 𝓝 x) :
    Tendsto (fun r ↦ ballMean s x r μ) (𝓝[>] 0) (𝓝 (s x)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨c, hac, hc⟩ := EReal.exists_between_coe_real ha
    have hev := hs.lowerSemicontinuousOn x (mem_of_mem_nhds hx) c hc
    rw [nhdsWithin_eq_nhds.2 hx] at hev
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_closedBall_subset hev)] with r hr hsub
    exact hac.trans_le (le_ballMean_of_forall_le (measure_ball_pos μ x hr).ne'
      measure_ball_lt_top.ne fun _ hy ↦ le_of_lt (hsub hy))
  · exact (hs.eventually_ballMean_le hx).mono fun _ h ↦ h.trans_lt hb

variable [OpensMeasurableSpace E]

/-- A real constant is superharmonic on every set. -/
theorem isSuperharmonicOn_const [μ.IsOpenPosMeasure] (c : ℝ) :
    IsSuperharmonicOn (fun _ ↦ (c : EReal)) Ω μ where
  lowerSemicontinuousOn := lowerSemicontinuous_const.lowerSemicontinuousOn _
  ne_bot _ _ := EReal.coe_ne_bot c
  ballMean_le _ _ hr _ := (ballMean_const c hr).le
  exists_ne_top x hx := ⟨x, mem_connectedComponentIn hx, EReal.coe_ne_top c⟩

/-- Adding a real constant preserves superharmonicity. -/
theorem IsSuperharmonicOn.add_const [μ.IsOpenPosMeasure] (hs : IsSuperharmonicOn s Ω μ) (c : ℝ) :
    IsSuperharmonicOn (fun x ↦ s x + c) Ω μ where
  lowerSemicontinuousOn := (EReal.continuous_add_coe c).comp_lowerSemicontinuousOn
    hs.lowerSemicontinuousOn fun _ _ h ↦ add_le_add_left h _
  ne_bot x hx := EReal.add_ne_bot_iff.2 ⟨hs.ne_bot x hx, EReal.coe_ne_bot c⟩
  ballMean_le x r hr hsub := by
    rw [ballMean_add_const (measure_ball_pos μ x hr).ne']
    exact add_le_add_left (hs.ballMean_le hr hsub) _
  exists_ne_top x hx := by
    obtain ⟨y, hy, hfin⟩ := hs.exists_ne_top x hx
    exact ⟨y, hy, EReal.add_ne_top hfin (EReal.coe_ne_top c)⟩

/-- The supremum of an upward directed family is superharmonic provided it is finite
somewhere on each component. Directedness is required only on the domain. -/
theorem IsSuperharmonicOn.iSup_of_directed {ι : Type*} [Nonempty ι] {F : ι → E → EReal}
    (hF : ∀ i, IsSuperharmonicOn (F i) Ω μ)
    (hd : Directed (fun f g ↦ ∀ y ∈ Ω, f y ≤ g y) F)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, (⨆ i, F i y) ≠ ⊤) :
    IsSuperharmonicOn (fun y ↦ ⨆ i, F i y) Ω μ where
  lowerSemicontinuousOn := lowerSemicontinuousOn_iSup fun i ↦ (hF i).lowerSemicontinuousOn
  ne_bot y hy := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ne_bot_of_le_ne_bot ((hF i).ne_bot y hy) (le_iSup (fun j ↦ F j y) i)
  ballMean_le x r hr hsub := by
    rw [ballMean_iSup_of_directed
      (fun i ↦ (hF i).lowerSemicontinuousOn.mono hsub)
      (hd.mono fun _ _ h y hy ↦ h y (hsub hy))]
    exact iSup_mono fun i ↦ (hF i).ballMean_le hr hsub
  exists_ne_top := hfin

/-- The pointwise limit of an increasing net of superharmonic functions is superharmonic
if it is finite somewhere on each component. -/
theorem IsSuperharmonicOn.of_tendsto_of_monotone {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {F : ι → E → EReal}
    (hF : ∀ i, IsSuperharmonicOn (F i) Ω μ) (hm : ∀ x ∈ Ω, Monotone fun i ↦ F i x)
    (hlim : ∀ x ∈ Ω, Tendsto (fun i ↦ F i x) atTop (𝓝 (s x)))
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, s y ≠ ⊤) :
    IsSuperharmonicOn s Ω μ := by
  have heq : EqOn (fun x ↦ ⨆ i, F i x) s Ω :=
    fun x hx ↦ tendsto_nhds_unique (tendsto_atTop_iSup (hm x hx)) (hlim x hx)
  refine (IsSuperharmonicOn.iSup_of_directed hF ?_ ?_).congr heq
  · exact directed_of_isDirected_le fun _ _ hij x hx ↦ hm x hx hij
  · intro x hx
    obtain ⟨y, hy, h⟩ := hfin x hx
    exact ⟨y, hy, ne_of_eq_of_ne (heq (connectedComponentIn_subset Ω x hy)) h⟩

/-- On an open set, a superharmonic function dominates at every point each lower semicontinuous
function that it dominates almost everywhere. The measure must charge open sets: for the zero
measure every inequality holds almost everywhere. -/
theorem IsSuperharmonicOn.le_of_ae_le [μ.IsOpenPosMeasure] (ht : IsSuperharmonicOn t Ω μ)
    (hΩ : IsOpen Ω) (hs : LowerSemicontinuousOn s Ω) (h : s ≤ᵐ[μ.restrict Ω] t) :
    ∀ x ∈ Ω, s x ≤ t x := by
  intro x hx
  refine le_of_not_gt fun hlt ↦ ?_
  -- A real `c` strictly between `t x` and `s x` lies below `s`, so almost everywhere below `t`,
  -- on a small ball, and hence below the ball mean of `t`, which is at most `t x`.
  obtain ⟨c, htc, hcs⟩ := EReal.exists_between_coe_real hlt
  have hev := hs x hx c hcs
  rw [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hx)] at hev
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hev (hΩ.mem_nhds hx))
  have hρ₂ : 0 < ρ / 2 := half_pos hρ
  have hball : closedBall x (ρ / 2) ⊆ {y | (c : EReal) < s y} ∩ Ω :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hsub
  have hΩsub : closedBall x (ρ / 2) ⊆ Ω := fun y hy ↦ (hball hy).2
  have hae : (fun _ ↦ (c : EReal)) ≤ᵐ[μ.restrict (ball x (ρ / 2))] t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hΩsub) h,
      ae_restrict_mem measurableSet_ball] with y hy hyB
    exact (hball (ball_subset_closedBall hyB)).1.le.trans hy
  have hmean := (le_ballMean_of_forall_le (s := fun _ ↦ (c : EReal))
    (measure_ball_pos μ x hρ₂).ne' measure_ball_lt_top.ne fun _ _ ↦ le_rfl).trans
      (ballMean_mono_ae (ht.lowerSemicontinuousOn.mono hΩsub)
        (fun y hy ↦ ht.ne_bot y (hΩsub hy)) hae)
  exact htc.not_ge (hmean.trans (ht.ballMean_le hρ₂ hΩsub))

/-- On an open set, two superharmonic functions that are equal almost everywhere are equal. -/
theorem IsSuperharmonicOn.eqOn_of_ae_eq [μ.IsOpenPosMeasure] (hs : IsSuperharmonicOn s Ω μ)
    (ht : IsSuperharmonicOn t Ω μ) (hΩ : IsOpen Ω) (h : s =ᵐ[μ.restrict Ω] t) : EqOn s t Ω :=
  fun x hx ↦ le_antisymm (ht.le_of_ae_le hΩ hs.lowerSemicontinuousOn h.le x hx)
    (hs.le_of_ae_le hΩ ht.lowerSemicontinuousOn h.symm.le x hx)

omit [ProperSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- The function equal to `⊤` on an open set `U` and to `0` off it is lower semicontinuous and
never `⊥`, yet it is not superharmonic on any set that is a neighbourhood of a frontier point
`x` of `U`: its means over all sufficiently small balls about `x` are `⊤`, which exceeds its
value `0` at `x`.
Averaging after replacing `⊤` by `0` would give the mean `0` there instead and admit it. -/
theorem _root_.IsOpen.not_isSuperharmonicOn_indicator_top [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U) (hx : Ω ∈ 𝓝 x) (hxU : x ∈ frontier U) :
    ¬ IsSuperharmonicOn (U.indicator fun _ ↦ ⊤) Ω μ := by
  intro hs
  rw [hU.frontier_eq] at hxU
  obtain ⟨V, hV, hVfin⟩ := μ.finiteAt_nhds x
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hx hV)
  obtain ⟨y, hyU, hy⟩ := Metric.mem_closure_iff.1 hxU.1 r hr
  have hfin : μ (ball x r) ≠ ⊤ := ((measure_mono
    (ball_subset_closedBall.trans (hsub.trans inter_subset_right))).trans_lt hVfin).ne
  have hmean : ballMean (U.indicator fun _ ↦ ⊤) x r μ = ⊤ :=
    ballMean_eq_top_of_eventually_eq_top (c := 0) hfin
      (fun z _ ↦ by simpa using indicator_nonneg (fun _ _ ↦ le_top) z) (mem_ball'.2 hy)
      (eventually_of_mem (hU.mem_nhds hyU) fun z hz ↦ indicator_of_mem hz _)
  have h := hs.ballMean_le hr (hsub.trans inter_subset_left)
  rw [hmean, indicator_of_notMem hxU.2, top_le_iff] at h
  exact EReal.zero_ne_top h

end Metric

section Homothety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} {s : E → EReal}

/-- **Superharmonicity is invariant under homotheties.** For an additive Haar measure and `t ≠ 0`,
if `s` is superharmonic on `Ω`, then `y ↦ s (c + t • y)` is superharmonic on the preimage of `Ω`
under `y ↦ c + t • y`. -/
theorem IsSuperharmonicOn.comp_add_smul (hs : IsSuperharmonicOn s Ω μ) (c : E) {t : ℝ}
    (ht : t ≠ 0) :
    IsSuperharmonicOn (fun y ↦ s (c + t • y)) ((fun y ↦ c + t • y) ⁻¹' Ω) μ where
  lowerSemicontinuousOn := hs.lowerSemicontinuousOn.comp (by fun_prop) (mapsTo_preimage _ _)
  ne_bot _ hx := hs.ne_bot _ hx
  ballMean_le x r hr hsub := by
    rw [ballMean_comp_add_smul s c ht x r]
    refine hs.ballMean_le (mul_pos (norm_pos_iff.2 ht) hr) fun z hz ↦ ?_
    have hz' : c + t • (t⁻¹ • (z - c)) = z := by rw [smul_inv_smul₀ ht, add_sub_cancel]
    rw [← hz']
    exact hsub (by
      rwa [← preimage_add_smul_closedBall_add_smul_norm c x (norm_pos_iff.2 ht), mem_preimage, hz'])
  exists_ne_top x hx := by
    obtain ⟨z, hz, hzt⟩ := hs.exists_ne_top _ hx
    -- The inverse homothety maps the component of `c + t • x` in `Ω` into that of `x`.
    have himage : (fun z ↦ t⁻¹ • (z - c)) '' Ω = (fun y ↦ c + t • y) ⁻¹' Ω :=
      congrFun (image_eq_preimage_of_inverse (f := fun z ↦ t⁻¹ • (z - c))
        (g := fun y ↦ c + t • y) (fun z ↦ by simp [smul_inv_smul₀ ht])
        (fun y ↦ by simp [inv_smul_smul₀ ht])) Ω
    have hmaps := (show ContinuousOn (fun z ↦ t⁻¹ • (z - c)) Ω by fun_prop)
      |>.mapsTo_connectedComponentIn hx hz
    rw [himage, add_sub_cancel_left, inv_smul_smul₀ ht] at hmaps
    exact ⟨_, hmaps, by simpa [smul_inv_smul₀ ht] using hzt⟩

end Homothety

section Integrability

/-! ### Local integrability -/

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [ProperSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Set E} {s : E → EReal} {x : E} {r : ℝ}

/-- On an open ball whose closed ball lies in the domain and whose centre is not a pole, a
superharmonic function is finite almost everywhere and has integrable real part. -/
private theorem IsSuperharmonicOn.integrableOn_and_ae_ne_top_of_ne_top
    (hs : IsSuperharmonicOn s Ω μ) (hr : 0 < r) (hsub : closedBall x r ⊆ Ω) (hx : s x ≠ ⊤) :
    IntegrableOn (fun y ↦ (s y).toReal) (ball x r) μ ∧ ∀ᵐ y ∂μ.restrict (ball x r), s y ≠ ⊤ := by
  have hlsc := hs.lowerSemicontinuousOn.mono hsub
  have hbot y (hy : y ∈ closedBall x r) := hs.ne_bot y (hsub hy)
  have hmean := ne_top_of_le_ne_top hx (hs.ballMean_le hr hsub)
  exact ⟨hlsc.integrableOn_toReal_of_ballMean_ne_top hbot hmean,
    hlsc.ae_ne_top_of_ballMean_ne_top hbot hmean⟩

variable [μ.IsOpenPosMeasure]

/-- Every point of an open domain lies in an open ball whose closed ball lies in the domain and
whose centre is not a pole of the superharmonic function. -/
private theorem IsSuperharmonicOn.exists_mem_ball_ne_top (hs : IsSuperharmonicOn s Ω μ)
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    ∃ z ρ, 0 < ρ ∧ closedBall z ρ ⊆ Ω ∧ s z ≠ ⊤ ∧ x ∈ ball z ρ := by
  -- The set of such points is open, and it is closed in each connected component of `Ω`,
  -- because a ball around a point of it contains points that are not poles.
  set G := {y | ∃ z ρ, 0 < ρ ∧ closedBall z ρ ⊆ Ω ∧ s z ≠ ⊤ ∧ y ∈ ball z ρ}
  have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun y ⟨z, ρ, hρ, hsub, hz, hy⟩ ↦
    mem_of_superset (isOpen_ball.mem_nhds hy) fun w hw ↦ ⟨z, ρ, hρ, hsub, hz, hw⟩
  have hball {y : E} (hy : y ∈ Ω) : ∃ ε > 0, closedBall y ε ⊆ Ω :=
    nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hy)
  obtain ⟨y, hyC, hy⟩ := hs.exists_ne_top x hx
  obtain ⟨ρ, hρ, hρsub⟩ := hball (connectedComponentIn_subset Ω x hyC)
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hG
    ⟨y, hyC, y, ρ, hρ, hρsub, hy, mem_ball_self hρ⟩ ?_ (mem_connectedComponentIn hx)
  rintro w ⟨hwG, hwC⟩
  obtain ⟨ε, hε, hεsub⟩ := hball (connectedComponentIn_subset Ω x hwC)
  obtain ⟨v, ⟨z, ρ', hρ', hsub', hz, hvz⟩, hv⟩ :=
    Metric.mem_closure_iff.1 hwG (ε / 2) (by positivity)
  -- Some point of `ball z ρ' ∩ ball w (ε / 2)` is not a pole.
  set V := ball z ρ' ∩ ball w (ε / 2)
  have hV : μ.restrict V ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (isOpen_ball.inter isOpen_ball).measure_ne_zero μ ⟨v, hvz, mem_ball_comm.1 hv⟩
  have := ae_neBot.2 hV
  obtain ⟨u, hu, huV⟩ := ((ae_restrict_of_ae_restrict_of_subset (inter_subset_left : V ⊆ _)
    (hs.integrableOn_and_ae_ne_top_of_ne_top hρ' hsub' hz).2).and
      (ae_restrict_mem (measurableSet_ball.inter measurableSet_ball))).exists
  have hwu : dist w u < ε / 2 := mem_ball.1 huV.2 |>.trans_eq' (dist_comm _ _)
  refine ⟨u, ε / 2, by positivity, (closedBall_subset_closedBall' ?_).trans hεsub, hu, hwu⟩
  rw [dist_comm]
  linarith

/-- **Local integrability.** A superharmonic function on an open set has locally integrable real
part there. See Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Theorem 4.17,
for subharmonic functions. -/
theorem IsSuperharmonicOn.locallyIntegrableOn (hs : IsSuperharmonicOn s Ω μ) (hΩ : IsOpen Ω) :
    LocallyIntegrableOn (fun y ↦ (s y).toReal) Ω μ := fun x hx ↦ by
  obtain ⟨z, ρ, hρ, hsub, hz, hxz⟩ := hs.exists_mem_ball_ne_top hΩ hx
  exact ⟨ball z ρ, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxz),
    (hs.integrableOn_and_ae_ne_top_of_ne_top hρ hsub hz).1⟩

/-- A superharmonic function on an open set is finite almost everywhere there. -/
theorem IsSuperharmonicOn.ae_ne_top (hs : IsSuperharmonicOn s Ω μ) (hΩ : IsOpen Ω) :
    ∀ᵐ y ∂μ.restrict Ω, s y ≠ ⊤ := by
  rw [ae_restrict_iff' hΩ.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  obtain ⟨z, ρ, hρ, hsub, hz, hxz⟩ := hs.exists_mem_ball_ne_top hΩ (not_imp.1 hx).1
  have hae := (hs.integrableOn_and_ae_ne_top_of_ne_top hρ hsub hz).2
  rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hae
  refine ⟨_ ∩ ball z ρ, inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hxz), measure_mono_null ?_ hae⟩
  rintro y ⟨hy, hyB⟩
  exact fun h ↦ hy fun _ ↦ h hyB

/-- A superharmonic function on an open set is finite at some point of every nonempty open
subset, since its poles form a null set. -/
theorem IsSuperharmonicOn.exists_mem_ne_top_of_isOpen {U : Set E} (hs : IsSuperharmonicOn s Ω μ)
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hne : U.Nonempty) (hUΩ : U ⊆ Ω) : ∃ y ∈ U, s y ≠ ⊤ :=
  Measure.exists_mem_of_measure_ne_zero_of_ae (hU.measure_ne_zero μ hne)
    (ae_restrict_of_ae_restrict_of_subset hUΩ (hs.ae_ne_top hΩ))

/-- On every closed ball in an open domain, a superharmonic function has integrable real part
over the open ball and is finite almost everywhere there. -/
private theorem IsSuperharmonicOn.integrableOn_ball_and_ae_ne_top (hs : IsSuperharmonicOn s Ω μ)
    (hΩ : IsOpen Ω) (hsub : closedBall x r ⊆ Ω) :
    IntegrableOn (fun y ↦ (s y).toReal) (ball x r) μ ∧ ∀ᵐ y ∂μ.restrict (ball x r), s y ≠ ⊤ :=
  ⟨((hs.locallyIntegrableOn hΩ).integrableOn_compact_subset hsub
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall,
    ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hsub) (hs.ae_ne_top hΩ)⟩

/-- **Restriction to an open subset.** A superharmonic function on an open set is superharmonic
on every open subset. Its poles form a null set, so every connected component of the subset, being
open and nonempty, contains a point where the function is finite. -/
theorem IsSuperharmonicOn.mono [LocallyConnectedSpace E] {V : Set E}
    (hs : IsSuperharmonicOn s Ω μ) (hΩ : IsOpen Ω) (hV : IsOpen V) (hVΩ : V ⊆ Ω) :
    IsSuperharmonicOn s V μ where
  lowerSemicontinuousOn := hs.lowerSemicontinuousOn.mono hVΩ
  ne_bot y hy := hs.ne_bot y (hVΩ hy)
  ballMean_le _ _ hr hsub := hs.ballMean_le hr (hsub.trans hVΩ)
  exists_ne_top y hy :=
    hs.exists_mem_ne_top_of_isOpen hΩ hV.connectedComponentIn ⟨y, mem_connectedComponentIn hy⟩
      ((connectedComponentIn_subset V y).trans hVΩ)

/-- On every closed ball in an open domain, the mean of a superharmonic function is the Lebesgue
average of its real part over the open ball. -/
theorem IsSuperharmonicOn.ballMean_eq_setAverage_toReal (hs : IsSuperharmonicOn s Ω μ)
    (hΩ : IsOpen Ω) (hsub : closedBall x r ⊆ Ω) :
    ballMean s x r μ = ((⨍ y in ball x r, (s y).toReal ∂μ : ℝ) : EReal) := by
  obtain ⟨hint, hae⟩ := hs.integrableOn_ball_and_ae_ne_top hΩ hsub
  exact (hs.lowerSemicontinuousOn.mono hsub).ballMean_eq_setAverage_toReal
    (fun y hy ↦ hs.ne_bot y (hsub hy))
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) (ballMean_le_setAverage_toReal hint hae))

/-- On every closed ball in an open domain, the extended-real integral of a superharmonic function
over the open ball is the Lebesgue integral of its real part. In particular it is finite. -/
theorem IsSuperharmonicOn.erealIntegral_ball_eq_setIntegral_toReal
    (hs : IsSuperharmonicOn s Ω μ) (hΩ : IsOpen Ω) (hsub : closedBall x r ⊆ Ω) :
    erealIntegral (μ.restrict (ball x r)) s = ((∫ y in ball x r, (s y).toReal ∂μ : ℝ) : EReal) := by
  have hint : IntegrableOn (fun y ↦ (s y).toReal) (ball x r) μ :=
    ((hs.locallyIntegrableOn hΩ).integrableOn_compact_subset hsub
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  -- On the ball, `s` is never `⊥` and almost everywhere not `⊤`, so it is the coercion of its
  -- real part almost everywhere.
  have hae : s =ᵐ[μ.restrict (ball x r)] fun y ↦ ((s y).toReal : EReal) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hsub)
      (hs.ae_ne_top hΩ), ae_restrict_mem measurableSet_ball] with y hy hyB
    exact (EReal.coe_toReal hy (hs.ne_bot y (hsub (ball_subset_closedBall hyB)))).symm
  rw [erealIntegral_congr_ae hae, erealIntegral_coe hint]

/-- **Super-mean-value inequality for Lebesgue averages.** A superharmonic function on an open
set dominates the average of its real part over every open ball `ball x r` whose closed ball
`closedBall x r` lies in the set. -/
theorem IsSuperharmonicOn.setAverage_toReal_le (hs : IsSuperharmonicOn s Ω μ) (hΩ : IsOpen Ω)
    (hr : 0 < r) (hsub : closedBall x r ⊆ Ω) :
    ((⨍ y in ball x r, (s y).toReal ∂μ : ℝ) : EReal) ≤ s x :=
  (hs.ballMean_eq_setAverage_toReal hΩ hsub).symm.trans_le (hs.ballMean_le hr hsub)

/-- **The real part has the super-mean-value property almost everywhere.** For a superharmonic
function on an open set, at almost every point `x` of the set, which is not a pole, the real part
dominates its average over every open ball `ball x r` whose closed ball lies in the set. -/
theorem IsSuperharmonicOn.ae_setAverage_toReal_le (hs : IsSuperharmonicOn s Ω μ)
    (hΩ : IsOpen Ω) :
    ∀ᵐ x ∂μ, x ∈ Ω → ∀ r, 0 < r → closedBall x r ⊆ Ω →
      ⨍ y in ball x r, (s y).toReal ∂μ ≤ (s x).toReal := by
  filter_upwards [ae_imp_of_ae_restrict (hs.ae_ne_top hΩ)] with x hx hxΩ r hr hsub
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hx hxΩ) (hs.ne_bot x hxΩ)]
  exact hs.setAverage_toReal_le hΩ hr hsub

/-- **The sum of two superharmonic functions is superharmonic** on an open set `Ω` in a locally
connected space. -/
theorem IsSuperharmonicOn.add [LocallyConnectedSpace E] {t : E → EReal}
    (hs : IsSuperharmonicOn s Ω μ) (ht : IsSuperharmonicOn t Ω μ) (hΩ : IsOpen Ω) :
    IsSuperharmonicOn (fun x ↦ s x + t x) Ω μ where
  lowerSemicontinuousOn := hs.lowerSemicontinuousOn.add' ht.lowerSemicontinuousOn fun x hx ↦
    EReal.continuousAt_add (.inr (ht.ne_bot x hx)) (.inl (hs.ne_bot x hx))
  ne_bot x hx := EReal.add_ne_bot_iff.2 ⟨hs.ne_bot x hx, ht.ne_bot x hx⟩
  ballMean_le x r hr hsub := by
    obtain ⟨hints, haes⟩ := hs.integrableOn_ball_and_ae_ne_top hΩ hsub
    obtain ⟨hintt, haet⟩ := ht.integrableOn_ball_and_ae_ne_top hΩ hsub
    -- Both functions are finite almost everywhere, so almost everywhere on the ball the real part
    -- of the sum is the sum of the real parts, whose averages are dominated by the values at the
    -- centre.
    have heq : (fun y ↦ (s y + t y).toReal) =ᵐ[μ.restrict (ball x r)]
        fun y ↦ (s y).toReal + (t y).toReal := by
      filter_upwards [haes, haet, ae_restrict_mem measurableSet_ball] with y hsy hty hy
      have hyΩ := hsub (ball_subset_closedBall hy)
      exact EReal.toReal_add hsy (hs.ne_bot y hyΩ) hty (ht.ne_bot y hyΩ)
    have hae' : ∀ᵐ y ∂μ.restrict (ball x r), s y + t y ≠ ⊤ := by
      filter_upwards [haes, haet] with y hsy hty using EReal.add_ne_top hsy hty
    refine (ballMean_le_setAverage_toReal ((hints.add hintt).congr heq.symm) hae').trans ?_
    rw [average_congr heq, average_fun_add hints hintt, EReal.coe_add]
    exact add_le_add (hs.setAverage_toReal_le hΩ hr hsub) (ht.setAverage_toReal_le hΩ hr hsub)
  exists_ne_top x hx := by
    -- The component of `x` is open, so it has positive measure and contains a point at which
    -- neither function has a pole.
    obtain ⟨y, hyC, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (hΩ.connectedComponentIn.measure_ne_zero μ ⟨x, mem_connectedComponentIn hx⟩)
      (ae_restrict_of_ae_restrict_of_subset (connectedComponentIn_subset Ω x)
        ((hs.ae_ne_top hΩ).and (ht.ae_ne_top hΩ)))
    exact ⟨y, hyC, EReal.add_ne_top hy.1 hy.2⟩

end Integrability

/-- The function equal to `⊤` on the open unit ball and to `0` outside it is not superharmonic
on the whole space: it fails the super-mean-value inequality at every point of the unit
sphere. -/
theorem not_isSuperharmonicOn_indicator_ball_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    ¬ IsSuperharmonicOn ((ball (0 : E) 1).indicator fun _ ↦ ⊤) univ μ := by
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).2 zero_le_one
  exact isOpen_ball.not_isSuperharmonicOn_indicator_top univ_mem
    (by rwa [frontier_ball _ one_ne_zero])

/-- A harmonic function is superharmonic when regarded as extended-real valued. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.isSuperharmonicOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} {Ω : Set E} (hf : HarmonicOnNhd f Ω) :
    IsSuperharmonicOn (fun x ↦ (f x : EReal)) Ω μ where
  lowerSemicontinuousOn := (continuous_coe_real_ereal.comp_continuousOn
    hf.continuousOn).lowerSemicontinuousOn
  ne_bot _ _ := EReal.coe_ne_bot _
  ballMean_le _ _ hr hsub := by
    rw [(hf.continuousOn.mono hsub).ballMean_coe_eq_setAverage,
      (hf.mono hsub).setAverage_ball_eq hr]
  exists_ne_top _ hx := ⟨_, mem_connectedComponentIn hx, EReal.coe_ne_top _⟩

/-- Subtracting a harmonic function from a superharmonic function gives a superharmonic
function. -/
theorem IsSuperharmonicOn.sub_harmonicOnNhd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s : E → EReal} {h : E → ℝ} {Ω : Set E}
    (hs : IsSuperharmonicOn s Ω μ) (hh : HarmonicOnNhd h Ω) :
    IsSuperharmonicOn (fun x ↦ s x - h x) Ω μ where
  lowerSemicontinuousOn :=
    hs.lowerSemicontinuousOn.ereal_sub_coe hh.continuousOn.upperSemicontinuousOn
  ne_bot x hx := by
    simpa [sub_eq_add_neg, ← EReal.coe_neg] using hs.ne_bot x hx
  ballMean_le x r hr hsub := by
    rw [(hh.continuousOn.mono hsub).ballMean_sub_coe, (hh.mono hsub).setAverage_ball_eq hr]
    exact EReal.sub_le_sub (hs.ballMean_le hr hsub) le_rfl
  exists_ne_top x hx := by
    obtain ⟨y, hy, hfin⟩ := hs.exists_ne_top x hx
    exact ⟨y, hy, by simpa [sub_eq_add_neg, ← EReal.coe_neg] using hfin⟩

section Envelope

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} {u : E → EReal}

/-- Lower semicontinuous regularization preserves the super-mean-value inequality on
open sets. The original function need not be semicontinuous or finite. -/
theorem ballMean_lscRegularization_le (hΩ : IsOpen Ω)
    (hu : ∀ ⦃x : E⦄ ⦃r : ℝ⦄, 0 < r → closedBall x r ⊆ Ω → ballMean u x r μ ≤ u x)
    {x : E} {r : ℝ} (hr : 0 < r) (hsub : closedBall x r ⊆ Ω) :
    ballMean (lscRegularization u) x r μ ≤ lscRegularization u x := by
  -- The mean of the regularization is itself a lower semicontinuous local minorant of u.
  have hc := (lowerSemicontinuous_lscRegularization u).ballMean (μ := μ) r
  apply (hc.lowerSemicontinuousAt x).le_lscRegularization
  obtain ⟨R, hR, hsub'⟩ := hΩ.exists_gt_closedBall_subset hsub
  filter_upwards [ball_mem_nhds x (sub_pos.2 hR)] with z hz
  have hz' : closedBall z r ⊆ Ω :=
    (closedBall_subset_closedBall' (by linarith [mem_ball.1 hz] : r + dist z x ≤ R)).trans hsub'
  exact (ballMean_mono fun y _ ↦ lscRegularization_le u y).trans (hu hr hz')

/-- **Lower envelope theorem.** For a nonempty family of superharmonic functions locally
uniformly bounded below on an open set, the lower semicontinuous regularization of the
pointwise infimum is superharmonic there. It is finite somewhere on each component because
it lies below every member of the family. -/
theorem IsSuperharmonicOn.lscRegularization_iInf {ι : Type*} [Nonempty ι] {F : ι → E → EReal}
    (hF : ∀ i, IsSuperharmonicOn (F i) Ω μ) (hΩ : IsOpen Ω)
    (hbdd : ∀ x ∈ Ω, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, (c : EReal) ≤ F i y) :
    IsSuperharmonicOn (lscRegularization (fun y ↦ ⨅ i, F i y)) Ω μ where
  lowerSemicontinuousOn := (lowerSemicontinuous_lscRegularization _).lowerSemicontinuousOn Ω
  ne_bot x hx := by
    obtain ⟨c, hc⟩ := hbdd x hx
    rw [lscRegularization_def]
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot c)
      (le_liminf_of_le (by isBoundedDefault) (hc.mono fun y hy ↦ le_iInf (hy ·)))
  ballMean_le _ _ hr hsub := by
    refine ballMean_lscRegularization_le hΩ ?_ hr hsub
    intro z ρ hρ hz
    exact le_iInf fun i ↦ (ballMean_mono fun y _ ↦ iInf_le (fun j ↦ F j y) i).trans
      ((hF i).ballMean_le hρ hz)
  exists_ne_top x hx := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨y, hy, hfin⟩ := (hF i).exists_ne_top x hx
    exact ⟨y, hy, ne_top_of_le_ne_top hfin
      ((lscRegularization_le _ y).trans (iInf_le (fun j ↦ F j y) i))⟩

end Envelope

end TauCeti
