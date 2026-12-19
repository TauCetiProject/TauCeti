/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Real
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Density points and approximate continuity

A set `s` has density `0` at `x` (`TauCeti.HasDensityZeroAt`) when it has density `0` there in
the sense of `TauCeti.HasDensityAt` (closed balls, outer measure), and `x` is a density point of
`s` (`TauCeti.IsDensityPoint`) when `sᶜ` has density `0` at `x`. A function `f` from a metric
measure space to a metric space is *approximately continuous* at `x`
(`TauCeti.ApproximatelyContinuousAt`) if for every `ε > 0` the set `{y | ε ≤ dist (f y) (f x)}`
has density `0` at `x`. Continuity at `x` implies approximate continuity at `x`, but not
conversely: the indicator of a set that has density `0` at `x`, does not contain `x` and
accumulates at `x` is approximately continuous and discontinuous there.

## Main results

* `TauCeti.nullMeasurableSet_iff_ae_isDensityPoint`: a set is null-measurable iff almost every
  point of it is a density point of it;
* `AEMeasurable.ae_approximatelyContinuousAt`,
  `TauCeti.aemeasurable_of_ae_approximatelyContinuousAt` and
  `TauCeti.aemeasurable_iff_ae_approximatelyContinuousAt`: **Denjoy's theorem**, a function
  into a second-countable metric space is almost everywhere measurable iff it is approximately
  continuous almost everywhere, for a locally finite measure on a second-countable metric space
  with the Besicovitch covering property (Lebesgue measure on `ℝ`, for instance);
* `TauCeti.hasDerivAt_integral_of_approximatelyContinuousAt`: an almost everywhere bounded,
  almost everywhere strongly measurable `f : ℝ → E` is the derivative of `u ↦ ∫ t in a..u, f t`
  at every point where it is approximately continuous.

The definitions, `TauCeti.ApproximatelyContinuousAt.congr_ae` and the forward half of Denjoy's
theorem are adapted from `CKMA.ApproximatelyContinuousAt`,
`CKMA.ApproximatelyContinuousAt.congr_ae` and `CKMA.ae_approximatelyContinuousAt` in the file
`CKMA/Analysis/Real/ApproximateContinuity.lean` of B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>), rebased on Tau Ceti's `TauCeti.HasDensityAt` and its
Lebesgue density theorem `TauCeti.ae_hasDensityAt_indicator`.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, CRM Monograph Series 5, AMS 1994,
  Chapter II, §5: the definition p. 19, Theorem 5.2 (Denjoy) p. 19 and Theorem 5.5(a) p. 21.
-/

public section

open Filter Metric MeasureTheory Set Topology

namespace TauCeti

section Definition

variable {α Y : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [PseudoMetricSpace Y]
  {μ : Measure α} {f g : α → Y} {s : Set α} {x : α}

/-- `s` has **density `0`** at `x` with respect to `μ` (by default the volume):
`TauCeti.HasDensityAt μ s x 0`, for outer measure and centred closed balls. -/
abbrev HasDensityZeroAt (s : Set α) (x : α) (μ : Measure α := by volume_tac) : Prop :=
  HasDensityAt μ s x 0

/-- `x` is a **density point** of `s` with respect to `μ` (by default the volume): the
complement of `s` has density `0` at `x`. -/
def IsDensityPoint (s : Set α) (x : α) (μ : Measure α := by volume_tac) : Prop :=
  HasDensityZeroAt sᶜ x μ

theorem isDensityPoint_iff : IsDensityPoint s x μ ↔ HasDensityAt μ sᶜ x 0 :=
  Iff.rfl

/-- `x` is a density point of `s` iff it lies in the essential exterior of `sᶜ`. -/
theorem isDensityPoint_iff_mem_essentialExterior :
    IsDensityPoint s x μ ↔ x ∈ essentialExterior μ sᶜ :=
  mem_essentialExterior.symm

/-- A density point of `s` is a density point of every superset of `s`. -/
theorem IsDensityPoint.mono {t : Set α} (h : IsDensityPoint s x μ) (hst : s ⊆ t) :
    IsDensityPoint t x μ :=
  isDensityPoint_iff_mem_essentialExterior.2 (essentialExterior_anti (compl_subset_compl.2 hst)
    (isDensityPoint_iff_mem_essentialExterior.1 h))

/-- `f` is **approximately continuous** at `x` with respect to `μ` (by default the volume): for
every `ε > 0` the set `{y | ε ≤ dist (f y) (f x)}` has density `0` at `x`. Where the small
closed balls around `x` are `μ`-null or of infinite measure every set has density `0` at `x`
(`TauCeti.HasDensityAt`), so every function is approximately continuous there. -/
def ApproximatelyContinuousAt (f : α → Y) (x : α) (μ : Measure α := by volume_tac) : Prop :=
  ∀ ε > (0 : ℝ), HasDensityZeroAt {y | ε ≤ dist (f y) (f x)} x μ

theorem approximatelyContinuousAt_iff : ApproximatelyContinuousAt f x μ ↔
    ∀ ε > (0 : ℝ), HasDensityAt μ {y | ε ≤ dist (f y) (f x)} x 0 :=
  Iff.rfl

/-- Approximate continuity at `x` depends only on the almost-everywhere class of `f` and on the
value `f x`. -/
theorem ApproximatelyContinuousAt.congr_ae (hg : ApproximatelyContinuousAt g x μ)
    (hfg : f =ᵐ[μ] g) (hx : f x = g x) : ApproximatelyContinuousAt f x μ := fun ε hε ↦
  (hg ε hε).congr_ae (eventuallyEqSet_iff.2 (hfg.mono fun y hy ↦ by
    simp only [mem_ofPred_eq, hy, hx]))

/-- A function continuous at `x` is approximately continuous at `x`. -/
theorem _root_.ContinuousAt.approximatelyContinuousAt (hf : ContinuousAt f x) :
    ApproximatelyContinuousAt f x μ := fun ε hε ↦ by
  have h0 : HasDensityAt μ (∅ : Set α) x 0 := by
    simp only [hasDensityAt_iff, empty_inter, measure_empty, ENNReal.zero_div, tendsto_const_nhds]
  refine h0.congr_of_eventuallyEq (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hf.eventually (ball_mem_nhds (f x) hε)] with y hy
  exact iff_of_false (notMem_empty y) (not_le.2 (mem_ball.1 hy))

end Definition

section Denjoy

variable {α Y : Type*} [MetricSpace α] [MeasurableSpace α] [SecondCountableTopology α]
  [BorelSpace α] [HasBesicovitchCovering α] {μ : Measure α} [IsLocallyFiniteMeasure μ]
  [PseudoMetricSpace Y] {f : α → Y} {s : Set α}

/-- **Lebesgue's density theorem** for density points: almost every point of a null-measurable
set is a density point of it. -/
theorem _root_.MeasureTheory.NullMeasurableSet.ae_isDensityPoint (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, x ∈ s → IsDensityPoint s x μ := by
  filter_upwards [ae_hasDensityAt_indicator hs.compl] with x hx hxs
  rwa [indicator_of_notMem (not_not.2 hxs)] at hx

/-- A set almost every point of which is a density point of it is null-measurable. Its
complement may be replaced by a measurable hull `G`, with the same densities; by Lebesgue's
density theorem `G` has density `1` at almost every point of `G`, so `s ∩ G` is null, and `s` is
the measurable set `Gᶜ` up to it. -/
theorem nullMeasurableSet_of_ae_isDensityPoint (h : ∀ᵐ x ∂μ, x ∈ s → IsDensityPoint s x μ) :
    NullMeasurableSet s μ := by
  set G := toMeasurable μ sᶜ
  have hG (x : α) (hx : IsDensityPoint s x μ) : HasDensityAt μ G x 0 := by
    rw [isDensityPoint_iff, hasDensityAt_iff] at hx
    rw [hasDensityAt_iff]
    simpa only [G, Measure.measure_toMeasurable_inter_of_sfinite measurableSet_closedBall] using hx
  have hnull : μ (s ∩ G) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h, ae_hasDensityAt_indicator
      (measurableSet_toMeasurable μ sᶜ).nullMeasurableSet] with x hx hd hxG
    rw [indicator_of_mem hxG.2, Pi.one_apply] at hd
    exact zero_ne_one ((hG x (hx hxG.1)).unique hd)
  have hs : s = Gᶜ ∪ (s ∩ G) := by
    ext y
    by_cases hy : y ∈ G
    · simp only [mem_union, mem_compl_iff, hy, not_true_eq_false, mem_inter_iff, and_true,
        false_or]
    · simp only [mem_union, mem_compl_iff, hy, not_false_eq_true, mem_inter_iff, and_false,
        or_false, iff_true]
      exact not_not.1 fun hys ↦ hy (subset_toMeasurable μ sᶜ hys)
  rw [hs]
  exact (measurableSet_toMeasurable μ sᶜ).compl.nullMeasurableSet.union (.of_null hnull)

/-- A set is null-measurable iff almost every point of it is a density point of it. -/
theorem nullMeasurableSet_iff_ae_isDensityPoint :
    NullMeasurableSet s μ ↔ ∀ᵐ x ∂μ, x ∈ s → IsDensityPoint s x μ :=
  ⟨NullMeasurableSet.ae_isDensityPoint, nullMeasurableSet_of_ae_isDensityPoint⟩

/-- **Denjoy's theorem, forward half.** An almost everywhere measurable function into a
second-countable metric space is approximately continuous almost everywhere. -/
theorem _root_.AEMeasurable.ae_approximatelyContinuousAt [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂μ, ApproximatelyContinuousAt f x μ := by
  have key (g : α → Y) (hg : Measurable g) : ∀ᵐ x ∂μ, ApproximatelyContinuousAt g x μ := by
    have hall : ∀ᵐ x ∂μ, ∀ U ∈ TopologicalSpace.countableBasis Y,
        x ∈ g ⁻¹' U → IsDensityPoint (g ⁻¹' U) x μ :=
      (ae_ball_iff (TopologicalSpace.countable_countableBasis Y)).2 fun U hU ↦
        ((TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet.preimage
          hg).nullMeasurableSet.ae_isDensityPoint
    filter_upwards [hall] with x hx ε hε
    obtain ⟨U, hU, hxU, hUball⟩ :=
      (TopologicalSpace.isBasis_countableBasis Y).mem_nhds_iff.1 (ball_mem_nhds (g x) hε)
    have hsub : {y | ε ≤ dist (g y) (g x)} ⊆ (g ⁻¹' U)ᶜ := fun y hy hyU ↦
      not_lt.2 hy (mem_ball.1 (hUball hyU))
    exact mem_essentialExterior.1 (essentialExterior_anti hsub
      (mem_essentialExterior.2 (hx U hU hxU)))
  filter_upwards [key _ hf.measurable_mk, hf.ae_eq_mk] with x hx hfx
  exact hx.congr_ae hf.ae_eq_mk hfx

/-- **Denjoy's theorem, backward half.** A function into a second-countable metric space that is
approximately continuous almost everywhere is almost everywhere measurable. -/
theorem aemeasurable_of_ae_approximatelyContinuousAt [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (h : ∀ᵐ x ∂μ, ApproximatelyContinuousAt f x μ) :
    AEMeasurable f μ := by
  refine NullMeasurable.aemeasurable (μ := μ) ?_
  refine measurable_of_isOpen fun U hU ↦ ?_
  -- a measurable set for the completed σ-algebra is a null-measurable set
  have hU' : NullMeasurableSet (f ⁻¹' U) μ :=
    nullMeasurableSet_of_ae_isDensityPoint (h.mono fun x hx hxU ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hxU
      have hsub : (f ⁻¹' U)ᶜ ⊆ {y | ε ≤ dist (f y) (f x)} := fun y hy ↦
        not_lt.1 fun hlt ↦ hy (hball (mem_ball.2 hlt))
      exact mem_essentialExterior.1 (essentialExterior_anti hsub
        (mem_essentialExterior.2 (hx ε hε))))
  exact hU'

/-- **Denjoy's theorem** (Bruckner, Chapter II, Theorem 5.2): a function into a second-countable
metric space is almost everywhere measurable iff it is approximately continuous almost
everywhere. -/
theorem aemeasurable_iff_ae_approximatelyContinuousAt [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    AEMeasurable f μ ↔ ∀ᵐ x ∂μ, ApproximatelyContinuousAt f x μ :=
  ⟨AEMeasurable.ae_approximatelyContinuousAt, aemeasurable_of_ae_approximatelyContinuousAt⟩

end Denjoy

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
  {C x : ℝ}

/-- **Approximately continuous functions are derivatives** (Bruckner, Chapter II, Theorem 5.5(a)):
if `f : ℝ → E` is almost everywhere strongly measurable and almost everywhere bounded, then at
every point `x` of approximate continuity of `f` the indefinite integral `u ↦ ∫ t in a..u, f t`
has derivative `f x`. -/
theorem hasDerivAt_integral_of_approximatelyContinuousAt (hf : AEStronglyMeasurable f)
    (hC : ∀ᵐ y, ‖f y‖ ≤ C) (a : ℝ) (hx : ApproximatelyContinuousAt f x) :
    HasDerivAt (fun u ↦ ∫ t in a..u, f t) (f x) x := by
  have hint (u v : ℝ) : IntervalIntegrable f volume u v :=
    intervalIntegrable_iff.2 (Measure.integrableOn_of_bounded ((measure_mono
      uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne hf
      (ae_restrict_of_ae hC))
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  -- the set `A` where `f` is at least `c / 2` away from `f x` has density `0` at `x`
  set A := {y | c / 2 ≤ ‖f y - f x‖}
  have hA : NullMeasurableSet A :=
    nullMeasurableSet_le aemeasurable_const (hf.sub aestronglyMeasurable_const).norm.aemeasurable
  have hxA : HasDensityAt volume A x 0 := by
    simpa only [dist_eq_norm] using hx (c / 2) (half_pos hc)
  have hD := Real.hasDerivAt_integral_indicator_of_hasDensityAt_zero hA x hxA
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hD
  set K := |C| + ‖f x‖
  have hK : 0 ≤ K := by positivity
  filter_upwards [hD (show 0 < c / (2 * (K + 1)) by positivity)] with h hh
  simp only [intervalIntegral.integral_same, sub_zero, smul_zero, Real.norm_eq_abs] at hh
  have hconst : h • f x = ∫ _ in x..x + h, f x := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left]
  rw [intervalIntegral.integral_interval_sub_left (hint a (x + h)) (hint a x), hconst,
    ← intervalIntegral.integral_sub (hint _ _) intervalIntegrable_const]
  have hgi : IntervalIntegrable (fun t ↦ c / 2 + K * A.indicator 1 t) volume x (x + h) :=
    intervalIntegrable_const.add ((intervalIntegrable_indicator_one hA _ _).const_mul K)
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le ?_ hgi).trans ?_
  · filter_upwards [ae_restrict_of_ae hC] with t ht
    by_cases htA : t ∈ A
    · rw [indicator_of_mem htA, Pi.one_apply, mul_one]
      linarith [norm_sub_le (f t) (f x), le_abs_self C, half_pos hc]
    · rw [indicator_of_notMem htA, mul_zero, add_zero]
      exact (not_le.1 htA).le
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegrable_indicator_one hA _ _).const_mul K), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul, add_sub_cancel_left, Real.norm_eq_abs]
  have hKc : K * (c / (2 * (K + 1))) ≤ c / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  calc |h * (c / 2) + K * ∫ t in x..x + h, A.indicator 1 t|
      ≤ |h| * (c / 2) + K * (c / (2 * (K + 1)) * |h|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (half_pos hc), abs_of_nonneg hK]
        gcongr
    _ ≤ c * |h| := by nlinarith [abs_nonneg h]

end Derivative

end TauCeti
