/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InfiniteDimensional
import TauCeti.MeasureTheory.Measure.Haar.Trim

/-!
# Divergence of integrals against a nonintegrable norm power

On a nontrivial finite-dimensional real normed space of dimension `d` with an additive Haar measure,
the power `‖x - b‖ ^ a` is not integrable near `b` when `a ≤ -d`. So its integral against a power of
the norm of any function that is continuous and nonzero at `b` is infinite. The same holds for every
`a ≤ 0` if all balls have infinite measure. This is the case for every translation-invariant measure
on an infinite-dimensional space that is positive on nonempty open sets, where `a ≤ 0` is the same
condition `a ≤ -d` for `d = Module.finrank ℝ E = 0`, and for every such measure on a
finite-dimensional space that is not a Haar measure. So the results below assume only translation
invariance and positivity on nonempty open sets. The measure may be defined on a finer `σ`-algebra
than the Borel one, such as the counting measure on all subsets.

## Main results

* `MeasureTheory.Measure.setLIntegral_ofReal_norm_sub_rpow_eq_top`: the integral of `‖x - b‖ ^ a`
  over a neighbourhood of `b` is infinite for `a ≤ -d`.
* `MeasureTheory.Measure.lintegral_enorm_rpow_mul_ofReal_norm_sub_rpow_eq_top`:
  `∫ ‖u‖ ^ p ‖x - b‖ ^ a = ∞` for `a ≤ -d` when `u` is continuous at `b` and `u b ≠ 0`.
-/

public section

open MeasureTheory Metric Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [Nontrivial E] (μ : Measure E) [μ.IsAddLeftInvariant] [μ.IsOpenPosMeasure]

/-- `MeasureTheory.Measure.setLIntegral_ofReal_norm_sub_rpow_eq_top` for a Borel measure. -/
private theorem setLIntegral_ofReal_norm_sub_rpow_eq_top_of_borelSpace [BorelSpace E] {a : ℝ}
    (ha : a ≤ -(Module.finrank ℝ E : ℝ)) {b : E} {S : Set E} (hS : S ∈ 𝓝 b) :
    ∫⁻ x in S, ENNReal.ofReal (‖x - b‖ ^ a) ∂μ = ∞ := by
  by_cases hfin : ∃ x r, 0 < r ∧ μ (ball x r) ≠ ∞
  · -- A ball of finite measure forces finite dimension, and `μ` is then a Haar measure.
    obtain ⟨x, r, hr, hxr⟩ := hfin
    have hE : FiniteDimensional ℝ E := by
      by_contra hE
      exact hxr (μ.measure_ball_eq_top_of_not_finiteDimensional hE x hr)
    have hr2 := half_pos hr
    have hμ : μ.IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ
      (closedBall x (r / 2)) (isCompact_closedBall _ _)
      ⟨x, ball_subset_interior_closedBall (mem_ball_self hr2)⟩
      (measure_closedBall_pos μ x hr2).ne'
      (ne_top_of_le_ne_top hxr (measure_mono (closedBall_subset_ball (half_lt_self hr))))
    rw [← TauCeti.setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior (mu := μ) ha
      (mem_interior_iff_mem_nhds.2 hS)]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [μ.ae_ne b] with x hx
    rw [← ofReal_norm, norm_sub_rev,
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx.symm))]
  · -- Near `b`, the integrand is at least `1` on a ball of infinite measure that avoids `b`.
    push Not at hfin
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 hS
    have hr' : 0 < min r 1 / 2 := by positivity
    obtain ⟨v, hv⟩ := exists_norm_eq E hr'.le
    have hball {x : E} (hx : x ∈ ball (b + v) (min r 1 / 2)) :
        0 < ‖x - b‖ ∧ ‖x - b‖ < min r 1 := by
      have h1 : ‖x - b - v‖ < min r 1 / 2 := by simpa [sub_sub] using mem_ball_iff_norm.1 hx
      constructor <;> linarith [norm_sub_norm_le v (x - b), norm_sub_rev v (x - b),
        norm_sub_norm_le (x - b) v]
    refine top_unique ?_
    calc ∞ = ∫⁻ _ in ball (b + v) (min r 1 / 2), 1 ∂μ := by rw [setLIntegral_one, hfin _ _ hr']
      _ ≤ ∫⁻ x in ball (b + v) (min r 1 / 2), ENNReal.ofReal (‖x - b‖ ^ a) ∂μ :=
          setLIntegral_mono' measurableSet_ball fun x hx ↦ ENNReal.one_le_ofReal.2 <|
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hball hx).1
              ((hball hx).2.le.trans (min_le_right _ _)) (ha.trans (by simp))
      _ ≤ ∫⁻ x in S, ENNReal.ofReal (‖x - b‖ ^ a) ∂μ :=
          lintegral_mono_set fun x hx ↦ hrS <|
            mem_ball_iff_norm.2 ((hball hx).2.trans_le (min_le_left _ _))

variable [OpensMeasurableSpace E]

/-- Let `d` be `Module.finrank ℝ E`, which is `0` in infinite dimension. On a nontrivial space, for
`a ≤ -d` the integral of `‖x - b‖ ^ a` over every neighbourhood of `b` is infinite. -/
theorem MeasureTheory.Measure.setLIntegral_ofReal_norm_sub_rpow_eq_top {a : ℝ}
    (ha : a ≤ -(Module.finrank ℝ E : ℝ)) {b : E} {S : Set E} (hS : S ∈ 𝓝 b) :
    ∫⁻ x in S, ENNReal.ofReal (‖x - b‖ ^ a) ∂μ = ∞ := by
  -- On an open ball the integral does not change when `μ` is restricted to the Borel sets.
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 hS
  refine top_unique (le_of_eq_of_le ?_ (lintegral_mono_set hrS))
  have hinv := isAddLeftInvariant_trim_borel μ
  have hpos := isOpenPosMeasure_trim_borel μ
  have hm := OpensMeasurableSpace.borel_le (X := E)
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [← setLIntegral_trim hm (by fun_prop) measurableSet_ball]
  exact (setLIntegral_ofReal_norm_sub_rpow_eq_top_of_borelSpace (μ.trim hm) ha
    (ball_mem_nhds b hr)).symm

/-- **Divergence against a nonintegrable norm power.** Let `d` be `Module.finrank ℝ E`, which is `0`
in infinite dimension. On a nontrivial space, if `u` is continuous at `b` with `u b ≠ 0` and
`a ≤ -d`, then `∫ ‖u‖ ^ p ‖x - b‖ ^ a = ∞`. -/
theorem MeasureTheory.Measure.lintegral_enorm_rpow_mul_ofReal_norm_sub_rpow_eq_top
    {F : Type*} [NormedAddGroup F] (p : ℝ) {a : ℝ} (ha : a ≤ -(Module.finrank ℝ E : ℝ)) {u : E → F}
    {b : E} (hu : ContinuousAt u b) (hb : u b ≠ 0) :
    ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x - b‖ ^ a) ∂μ = ∞ := by
  simp_rw [mul_comm (‖u _‖ₑ ^ p)]
  exact LowerSemicontinuousAt.lintegral_mul_eq_top (b := b)
    (ENNReal.continuous_rpow_const.continuousAt.comp hu.eNorm).lowerSemicontinuousAt
    (ENNReal.rpow_pos (eNorm_pos.2 hb) eNorm_ne_top).ne' fun _ hS ↦
      μ.setLIntegral_ofReal_norm_sub_rpow_eq_top ha hS
