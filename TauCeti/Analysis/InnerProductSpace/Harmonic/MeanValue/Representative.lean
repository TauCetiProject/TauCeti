/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.LiminfLimsup
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Mollification
import TauCeti.MeasureTheory.Covering.MovingBall
import TauCeti.MeasureTheory.Function.Lp.BallAverage
import TauCeti.MeasureTheory.Function.Lp.Subsequence
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.LocallyNull

/-!
# Superharmonic representatives of functions with the super-mean-value property

Let `U` be an open subset of a finite-dimensional real inner product space with an additive Haar
measure `μ`, and let `f : E → ℝ` be locally integrable on `U` with the **super-mean-value
property** at almost every point of `U`:

`⨍ z in ball x r, f z ∂μ ≤ f x` whenever `closedBall x r ⊆ U`.

Such a function is a superharmonic function up to a null set. Its ball means decrease with the
radius, so they converge at every point of `U` as the radius tends to `0`. The limit `s`, with
values in `(-∞, ⊤]`, is superharmonic in the sense of `TauCeti.IsSuperharmonicOn` and equals `f`
almost everywhere on `U` by the Lebesgue differentiation theorem
(`TauCeti.exists_isSuperharmonicOn_ae_eq_of_ae_setAverage_ball_le`).

This is how a limit of superharmonic functions in `L¹_loc(U)` becomes superharmonic, as in
Hartogs' lemma. The super-mean-value property, in this almost-everywhere form, passes to limits in
`L¹_loc(U)` (`TauCeti.ae_setAverage_ball_le_of_tendsto_setLIntegral_enorm_sub`). The value of the
limit at a point is at most the `liminf` of any functions dominating the ball means of the
sequence there (`TauCeti.le_liminf_of_tendsto_setLIntegral_enorm_sub`). For superharmonic
functions `sₖ`, each value `sₖ x` dominates the ball averages of the real part of `sₖ`, and this
is the inequality `s x ≤ liminf sₖ x` of Hartogs' lemma; it may be strict, even on a dense set.

## Main results

* `TauCeti.exists_isSuperharmonicOn_ae_eq_of_ae_setAverage_ball_le`: a locally integrable function
  with the super-mean-value property at almost every point has a superharmonic representative,
  which is the limit of its ball means at every point and dominates them.
* `TauCeti.ae_setAverage_ball_le_of_tendsto_setLIntegral_enorm_sub`: the super-mean-value property
  almost everywhere is closed under convergence in `L¹_loc(U)`.
* `TauCeti.le_liminf_of_tendsto_setLIntegral_enorm_sub`: the pointwise `liminf` inequality for
  limits in `L¹_loc(U)`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Theorem 4.18 and
  Proposition 4.21.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology

section Metric

variable {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E]
  {μ : Measure E} {U : Set E} {ι : Type*} {l : Filter ι} {f : ι → E → ℝ} {g : E → ℝ}

/-- Convergence in `L¹_loc(U)` gives convergence of the averages over every ball whose closure
lies in `U`. -/
private theorem tendsto_setAverage_ball_of_tendsto_setLIntegral_enorm_sub
    (hf : ∀ i, LocallyIntegrableOn (f i) U μ) (hg : LocallyIntegrableOn g U μ)
    (hlim : ∀ K, IsCompact K → K ⊆ U → Tendsto (fun i ↦ ∫⁻ x in K, ‖f i x - g x‖ₑ ∂μ) l (𝓝 0))
    {x : E} {r : ℝ} (hsub : closedBall x r ⊆ U) :
    Tendsto (fun i ↦ ⨍ z in ball x r, f i z ∂μ) l (𝓝 (⨍ z in ball x r, g z ∂μ)) := by
  have hK := isCompact_closedBall x r
  simp only [setAverage_eq, smul_eq_mul]
  refine Tendsto.const_mul _ (tendsto_integral_of_L1 _
    ((hg.integrableOn_compact_subset hsub hK).mono_set ball_subset_closedBall).aestronglyMeasurable
    (.of_forall fun i ↦ ((hf i).integrableOn_compact_subset hsub hK).mono_set
      ball_subset_closedBall) ?_)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim _ hK hsub)
    (fun _ ↦ zero_le) fun _ ↦ lintegral_mono_set ball_subset_closedBall

/-- **The super-mean-value property passes to limits in `L¹_loc`.** If the functions `f n`, locally
integrable on the open set `U`, satisfy `⨍ z in ball x r, f n z ∂μ ≤ f n x` at almost every
`x ∈ U` for every ball with `closedBall x r ⊆ U`, and `f n → g` in `L¹_loc(U)`, then `g` satisfies
the same inequality at almost every point of `U`. -/
theorem ae_setAverage_ball_le_of_tendsto_setLIntegral_enorm_sub [OpensMeasurableSpace E]
    (hU : IsOpen U)
    {f : ℕ → E → ℝ} (hf : ∀ n, LocallyIntegrableOn (f n) U μ) (hg : LocallyIntegrableOn g U μ)
    (hsup : ∀ n, ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      ⨍ z in ball x r, f n z ∂μ ≤ f n x)
    (hlim : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n ↦ ∫⁻ x in K, ‖f n x - g x‖ₑ ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U → ⨍ z in ball x r, g z ∂μ ≤ g x := by
  refine (ae_notMem_imp_of_forall_isCompact hU.isClosed_compl fun K hK hKU ↦ ?_).mono
    fun x hx hxU ↦ hx (not_not.2 hxU)
  rw [disjoint_compl_right_iff_subset] at hKU
  -- Along a subsequence, `f n → g` almost everywhere on `K`.
  obtain ⟨φ, hφ, hae⟩ := exists_subseq_ae_tendsto_of_tendsto_setLIntegral_enorm_sub
    (μ := μ.restrict K) (u := f)
    (fun n ↦ ((hf n).integrableOn_compact_subset hKU hK).aestronglyMeasurable)
    (hg.integrableOn_compact_subset hKU hK).aestronglyMeasurable fun L hL ↦ by
      rw [Measure.restrict_restrict hL.measurableSet]
      exact hlim _ (hL.inter_right hK.isClosed) (inter_subset_right.trans hKU)
  filter_upwards [hae, ae_restrict_of_ae (ae_all_iff.2 hsup), ae_restrict_mem hK.measurableSet]
    with x hx hxsup hxK r hr hsub
  exact le_of_tendsto_of_tendsto'
    ((tendsto_setAverage_ball_of_tendsto_setLIntegral_enorm_sub hf hg hlim hsub).comp
      hφ.tendsto_atTop) hx fun j ↦ hxsup _ (hKU hxK) r hr hsub

/-- **Hartogs' `liminf` inequality.** Let `f i → g` in `L¹_loc(U)`, and let `a` be the limit of the
averages of `g` over the balls `ball x r` as `r → 0⁺`, where `U` is a neighbourhood of `x`. If each
`b i` dominates the averages of `f i` over the balls about `x` whose closures lie in `U`, then
`a ≤ liminf b`.

Take `b i = sᵢ x` for superharmonic functions `sᵢ` whose real parts `fᵢ` have their ball averages
at most `sᵢ x`, and `a = s x` for the superharmonic representative `s` of `g` given by
`TauCeti.exists_isSuperharmonicOn_ae_eq_of_ae_setAverage_ball_le`. Then this is the inequality
`s x ≤ liminf sᵢ x` of Hartogs' lemma. -/
theorem le_liminf_of_tendsto_setLIntegral_enorm_sub {x : E} {a : EReal} {b : ι → EReal}
    (hf : ∀ i, LocallyIntegrableOn (f i) U μ) (hg : LocallyIntegrableOn g U μ)
    (hlim : ∀ K, IsCompact K → K ⊆ U → Tendsto (fun i ↦ ∫⁻ y in K, ‖f i y - g y‖ₑ ∂μ) l (𝓝 0))
    (hx : U ∈ 𝓝 x)
    (ha : Tendsto (fun r ↦ ((⨍ y in ball x r, g y ∂μ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 a))
    (hb : ∀ i r, 0 < r → closedBall x r ⊆ U → ((⨍ y in ball x r, f i y ∂μ : ℝ) : EReal) ≤ b i) :
    a ≤ liminf b l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  refine le_of_tendsto ha ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_closedBall_subset hx)]
    with r hr hsub
  rw [← ((continuous_coe_real_ereal.tendsto _).comp
    (tendsto_setAverage_ball_of_tendsto_setLIntegral_enorm_sub hf hg hlim hsub)).liminf_eq]
  exact liminf_le_liminf (.of_forall fun i ↦ hb i r hr hsub)

end Metric

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ}
  {U : Set E}

/-- The ball means of a function with the super-mean-value property decrease with the radius. -/
private theorem setAverage_ball_le_setAverage_ball_of_ae_setAverage_ball_le (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U μ)
    (hsup : ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U → ⨍ z in ball x r, f z ∂μ ≤ f x)
    {y : E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : closedBall y R ⊆ U) :
    ⨍ z in ball y R, f z ∂μ ≤ ⨍ z in ball y r, f z ∂μ := by
  have hneg (s : Set E) : ⨍ z in s, -f z ∂μ = -⨍ z in s, f z ∂μ := by
    simp only [setAverage_eq, integral_neg, smul_neg]
  have h := setAverage_ball_le_setAverage_ball_of_ae_le_setAverage_ball (u := fun z ↦ -f z) hU
    hf.neg (hsup.mono fun x hx hxU r hr hsub ↦ by
      simpa only [hneg, neg_le_neg_iff] using hx hxU r hr hsub) hr hrR hR
  simpa only [hneg, neg_le_neg_iff] using h

/-- The supremum of the averages of `f` over the balls about `x` whose closures lie in `U`. For
a function with the super-mean-value property it is the limit of these averages as the radius
tends to `0`. -/
private noncomputable def supSetAverageBall (μ : Measure E) (U : Set E) (f : E → ℝ) (x : E) :
    EReal :=
  ⨆ (r : ℝ) (_ : 0 < r ∧ closedBall x r ⊆ U), ((⨍ z in ball x r, f z ∂μ : ℝ) : EReal)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem setAverage_ball_le_supSetAverageBall {x : E} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x r ⊆ U) :
    ((⨍ z in ball x r, f z ∂μ : ℝ) : EReal) ≤ supSetAverageBall μ U f x :=
  le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r ∧ closedBall x r ⊆ U) ↦
    ((⨍ z in ball x r, f z ∂μ : ℝ) : EReal)) r ⟨hr, hsub⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem exists_lt_setAverage_ball_of_lt_supSetAverageBall {x : E} {a : EReal}
    (ha : a < supSetAverageBall μ U f x) :
    ∃ r, 0 < r ∧ closedBall x r ⊆ U ∧ a < ((⨍ z in ball x r, f z ∂μ : ℝ) : EReal) := by
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 ha
  obtain ⟨⟨hr0, hsub⟩, hr⟩ := lt_iSup_iff.1 hr
  exact ⟨r, hr0, hsub, hr⟩

/-- For a function with the super-mean-value property, `supSetAverageBall` is lower
semicontinuous: below its value at `x` lies the average over some ball about `x`, the average
over the ball of half the radius is larger, and it is continuous in the centre. -/
private theorem lowerSemicontinuousOn_supSetAverageBall (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U μ)
    (hsup : ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U → ⨍ z in ball x r, f z ∂μ ≤ f x) :
    LowerSemicontinuousOn (supSetAverageBall μ U f) U := by
  intro x _ a ha
  obtain ⟨r, hr, hsub, har⟩ := exists_lt_setAverage_ball_of_lt_supSetAverageBall ha
  have hcont : ContinuousAt (fun y ↦ ⨍ z in ball y (r / 2), f z ∂μ) x := by
    simpa only [← ballAverage_apply] using continuousAt_ballAverage_of_integrableOn
      (half_lt_self hr) (hf.integrableOn_compact_subset hsub (isCompact_closedBall x r))
  have hev := ((continuous_coe_real_ereal.tendsto _).comp hcont).eventually
    (lt_mem_nhds (har.trans_le (EReal.coe_le_coe_iff.2
      (setAverage_ball_le_setAverage_ball_of_ae_setAverage_ball_le hU hf hsup (half_pos hr)
        (half_le_self hr.le) hsub))))
  refine mem_nhdsWithin_of_mem_nhds ?_
  filter_upwards [hev, ball_mem_nhds x (half_pos hr)] with y hy hyx
  refine hy.trans_le (setAverage_ball_le_supSetAverageBall (half_pos hr)
    ((closedBall_subset_closedBall' ?_).trans hsub))
  rw [mem_ball] at hyx
  linarith

/-- **Superharmonic representative.** Let `f` be locally integrable on the open set `U`, with
the super-mean-value property `⨍ z in ball x r, f z ∂μ ≤ f x` at almost every `x ∈ U`, for every
ball with `closedBall x r ⊆ U`. Then there is a superharmonic function `s` on `U` that equals `f`
almost everywhere on `U`. At every point `x ∈ U`, the value `s x` is the limit of the averages
of `f` over `ball x r` as `r → 0⁺`, and it dominates each of these averages. -/
theorem exists_isSuperharmonicOn_ae_eq_of_ae_setAverage_ball_le (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U μ)
    (hsup : ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U → ⨍ z in ball x r, f z ∂μ ≤ f x) :
    ∃ s : E → EReal, IsSuperharmonicOn s U μ ∧ (∀ᵐ x ∂μ, x ∈ U → s x = f x) ∧
      (∀ x ∈ U, Tendsto (fun r ↦ ((⨍ z in ball x r, f z ∂μ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (s x))) ∧
      ∀ x r, 0 < r → closedBall x r ⊆ U → ((⨍ z in ball x r, f z ∂μ : ℝ) : EReal) ≤ s x := by
  set s := supSetAverageBall μ U f
  have hle {x : E} {r : ℝ} (hr : 0 < r) (hsub : closedBall x r ⊆ U) :
      ((⨍ z in ball x r, f z ∂μ : ℝ) : EReal) ≤ s x :=
    setAverage_ball_le_supSetAverageBall hr hsub
  -- Below `s x` a single radius already works, and then so do all smaller radii.
  have htendsto (x : E) (hx : x ∈ U) :
      Tendsto (fun r ↦ ((⨍ z in ball x r, f z ∂μ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (s x)) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨r, hr, hsub, har⟩ := exists_lt_setAverage_ball_of_lt_supSetAverageBall ha
      filter_upwards [Ioc_mem_nhdsGT hr] with r' hr'
      exact har.trans_le (EReal.coe_le_coe_iff.2
        (setAverage_ball_le_setAverage_ball_of_ae_setAverage_ball_le hU hf hsup hr'.1 hr'.2 hsub))
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_closedBall_subset (hU.mem_nhds hx))] with r hr hsub
      exact (hle hr hsub).trans_lt hb
  -- Lebesgue's differentiation theorem identifies the limit with `f` almost everywhere.
  have hae : ∀ᵐ x ∂μ, x ∈ U → s x = f x := by
    filter_upwards [μ.ae_tendsto_average_ball_of_locallyIntegrableOn hU hf] with x hx hxU
    exact tendsto_nhds_unique (htendsto x hxU) ((continuous_coe_real_ereal.tendsto _).comp (hx hxU))
  refine ⟨s, ⟨lowerSemicontinuousOn_supSetAverageBall hU hf hsup, fun x hx ↦ ?_,
    fun x r hr hsub ↦ ?_, fun x hx ↦ ?_⟩, hae, htendsto, fun x r hr hsub ↦ hle hr hsub⟩
  · obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hle hr hsub)
  · -- Continuous minorants of `s` lie below `f` almost everywhere on the ball.
    refine ballMean_le fun φ hφ ↦ le_trans (EReal.coe_le_coe_iff.2 ?_) (hle hr hsub)
    refine average_mono_ae
      ((φ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
        ball_subset_closedBall)
      ((hf.integrableOn_compact_subset hsub (isCompact_closedBall x r)).mono_set
        ball_subset_closedBall) ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_ball] with y hy hyB
    have hyU := hsub (ball_subset_closedBall hyB)
    exact EReal.coe_le_coe_iff.1 ((hφ y (ball_subset_closedBall hyB)).trans_eq (hy hyU))
  · -- Each connected component of `U` is open, so it has a point where `s = f` is finite.
    have hCo : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
    have := ae_restrict_neBot.2 (hCo.measure_ne_zero μ ⟨x, mem_connectedComponentIn hx⟩)
    obtain ⟨y, hyC, hy⟩ := ((ae_restrict_mem hCo.measurableSet).and
      (ae_restrict_of_ae hae)).exists
    exact ⟨y, hyC, (hy (connectedComponentIn_subset U x hyC)).symm ▸ EReal.coe_ne_top _⟩

end InnerProductSpace

end TauCeti
