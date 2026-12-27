/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.RadialCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Radial cut-off integrals and their sharp limits

Let `ν` be a measure on a space `Y`, `r : Y → ℝ` a measurable function, thought of as the distance
to a centre, and `g : Y → ℝ`. The integral of `g` over the sublevel set `{r < s}` is the limit of
the integrals `∫ φₙ(r / s) g dν` for the smooth cut-offs `φₙ = TauCeti.radialCutoffDeriv n`, which
increase to the indicator of `(-∞, 1)`. This file proves the facts needed to pass from an identity
for smooth cut-offs, integrated over an interval of radii, to the identity for sharp balls: the
smooth integrals are continuous in `s`, are dominated uniformly in `n` and `s`, and converge
to `∫_{r < s} g dν` for every `s > 0`, so their weighted integrals over an interval of radii
converge.

The last result evaluates such an integral of sharp integrals by Fubini's theorem. It is an
integration by parts for the function `s ↦ ∫_{r < s} g dν`, which need not be continuous:

`∫_a^b F'(s) (∫_{r < s} g dν) ds
  = F(b) ∫_{r < b} g dν - F(a) ∫_{r < a} g dν - ∫_{a ≤ r < b} F(r) g dν`.

## Main results

* `TauCeti.tendsto_integral_radialCutoffDeriv_div_mul`: `∫ φₙ(r / s) g dν → ∫_{r < s} g dν`.
* `TauCeti.continuousOn_integral_radialCutoffDeriv_div_mul`: continuity of the cut-off integral in
  the radius.
* `TauCeti.tendsto_intervalIntegral_mul_integral_radialCutoffDeriv_div_mul`: convergence of the
  weighted integrals over an interval of radii.
* `TauCeti.intervalIntegral_mul_setIntegral_lt_eq_sub`: integration by parts in the radius.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace TauCeti

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {r g : Y → ℝ} {R s : ℝ}

omit [MeasurableSpace Y] in
/-- For a radius `s ∈ (0, R]`, the cut-off `φₙ(r / s) g` is bounded by `|g|` and vanishes off
`{r ≤ R}`. -/
theorem norm_radialCutoffDeriv_div_mul_le (n : ℕ) (hs : 0 < s) (hsR : s ≤ R) (y : Y) :
    ‖radialCutoffDeriv n (r y / s) * g y‖ ≤ {y | r y ≤ R}.indicator (fun y ↦ ‖g y‖) y := by
  by_cases hy : r y ≤ R
  · rw [indicator_of_mem (by exact hy), norm_mul,
      Real.norm_of_nonneg (radialCutoffDeriv_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoffDeriv_le_one _ _)
  · rw [indicator_of_notMem (by exact hy), radialCutoffDeriv_of_one_le
      ((one_le_div hs).2 (hsR.trans (not_le.1 hy).le)), zero_mul, norm_zero]

variable (hr : Measurable r) (hg : IntegrableOn g {y | r y ≤ R} ν)
include hr hg

/-- The dominating function of the radial cut-offs is integrable. -/
private theorem integrable_indicator_norm : Integrable ({y | r y ≤ R}.indicator (‖g ·‖)) ν :=
  (integrable_indicator_iff (measurableSet_le hr measurable_const)).2 hg.norm

/-- The cut-off `φₙ(r / s) g` is almost everywhere strongly measurable for a radius
`s ∈ (0, R]`. -/
theorem aestronglyMeasurable_radialCutoffDeriv_div_mul (n : ℕ) (hs : 0 < s) (hsR : s ≤ R) :
    AEStronglyMeasurable (fun y ↦ radialCutoffDeriv n (r y / s) * g y) ν := by
  have hm : MeasurableSet {y | r y ≤ R} := measurableSet_le hr measurable_const
  have h : AEStronglyMeasurable
      (fun y ↦ radialCutoffDeriv n (r y / s) * {y | r y ≤ R}.indicator g y) ν :=
    (((contDiff_radialCutoffDeriv n (n := 0)).continuous.measurable.comp
      (hr.div_const s)).aestronglyMeasurable).mul
      ((aestronglyMeasurable_indicator_iff hm).2 hg.aestronglyMeasurable)
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  by_cases hy : r y ≤ R
  · simp only [indicator_of_mem (show y ∈ {y | r y ≤ R} from hy)]
  · simp only [radialCutoffDeriv_of_one_le ((one_le_div hs).2 (hsR.trans (not_le.1 hy).le)),
      zero_mul]

/-- The cut-off `φₙ(r / s) g` is integrable for a radius `s ∈ (0, R]`. -/
theorem integrable_radialCutoffDeriv_div_mul (n : ℕ) (hs : 0 < s) (hsR : s ≤ R) :
    Integrable (fun y ↦ radialCutoffDeriv n (r y / s) * g y) ν :=
  (integrable_indicator_norm hr hg).mono'
    (aestronglyMeasurable_radialCutoffDeriv_div_mul hr hg n hs hsR)
    (ae_of_all _ (norm_radialCutoffDeriv_div_mul_le n hs hsR))

/-- The cut-off integrals are bounded uniformly in the cut-off and in the radius `s ∈ (0, R]`. -/
theorem norm_integral_radialCutoffDeriv_div_mul_le (n : ℕ) (hs : 0 < s) (hsR : s ≤ R) :
    ‖∫ y, radialCutoffDeriv n (r y / s) * g y ∂ν‖ ≤ ∫ y in {y | r y ≤ R}, ‖g y‖ ∂ν := by
  rw [← integral_indicator (measurableSet_le hr measurable_const)]
  exact norm_integral_le_of_norm_le (integrable_indicator_norm hr hg)
    (ae_of_all _ (norm_radialCutoffDeriv_div_mul_le n hs hsR))

/-- The cut-off integrals `∫ φₙ(r / s) g dν` converge to `∫_{r < s} g dν` as `n → ∞`. -/
theorem tendsto_integral_radialCutoffDeriv_div_mul (hs : 0 < s) (hsR : s ≤ R) :
    Tendsto (fun n ↦ ∫ y, radialCutoffDeriv n (r y / s) * g y ∂ν) atTop
      (𝓝 (∫ y in {y | r y < s}, g y ∂ν)) := by
  rw [← integral_indicator (measurableSet_lt hr measurable_const)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ aestronglyMeasurable_radialCutoffDeriv_div_mul hr hg n hs hsR)
    (integrable_indicator_norm hr hg)
    (fun n ↦ ae_of_all _ (norm_radialCutoffDeriv_div_mul_le n hs hsR)) (ae_of_all _ fun y ↦ ?_)
  have h := (tendsto_radialCutoffDeriv (r y / s)).mul_const (g y)
  by_cases hy : r y < s
  · rw [indicator_of_mem (by exact hy)]
    simpa only [div_lt_one hs, hy, ite_true, one_mul] using h
  · rw [indicator_of_notMem (by exact hy)]
    simpa only [div_lt_one hs, hy, ite_false, zero_mul] using h

/-- The cut-off integral `∫ φₙ(r / s) g dν` is continuous in the radius `s ∈ (0, R]`. -/
theorem continuousOn_integral_radialCutoffDeriv_div_mul (n : ℕ) :
    ContinuousOn (fun s ↦ ∫ y, radialCutoffDeriv n (r y / s) * g y ∂ν) (Ioc 0 R) := by
  refine continuousOn_of_dominated (bound := {y | r y ≤ R}.indicator fun y ↦ ‖g y‖)
    (fun s hs ↦ aestronglyMeasurable_radialCutoffDeriv_div_mul hr hg n hs.1 hs.2)
    (fun s hs ↦ ae_of_all _ (norm_radialCutoffDeriv_div_mul_le n hs.1 hs.2))
    (integrable_indicator_norm hr hg) (ae_of_all _ fun y ↦ ?_)
  exact ((contDiff_radialCutoffDeriv n (n := 0)).continuous.comp_continuousOn
    (continuousOn_const.div continuousOn_id fun s (hs : s ∈ Ioc 0 R) ↦ hs.1.ne')).mul
      continuousOn_const

variable {a : ℝ} {w : ℝ → ℝ}

/-- A weighted cut-off integral is interval integrable in the radius. -/
theorem intervalIntegrable_mul_integral_radialCutoffDeriv_div_mul (n : ℕ) (ha : 0 < a)
    (haR : a ≤ R) (hw : ContinuousOn w (Icc a R)) :
    IntervalIntegrable (fun s ↦ w s * ∫ y, radialCutoffDeriv n (r y / s) * g y ∂ν)
      volume a R := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le haR]
  exact hw.mul ((continuousOn_integral_radialCutoffDeriv_div_mul hr hg n).mono
    fun s hs ↦ ⟨ha.trans_le hs.1, hs.2⟩)

/-- The weighted cut-off integrals are dominated, on an interval of radii, by a constant. -/
private theorem exists_norm_mul_integral_radialCutoffDeriv_div_mul_le (ha : 0 < a)
    (haR : a ≤ R) (hw : ContinuousOn w (Icc a R)) :
    ∃ C : ℝ, ∀ n, ∀ s ∈ Ι a R,
      ‖w s * ∫ y, radialCutoffDeriv n (r y / s) * g y ∂ν‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine ⟨C * ∫ y in {y | r y ≤ R}, ‖g y‖ ∂ν, fun n s hs ↦ ?_⟩
  rw [uIoc_of_le haR] at hs
  rw [norm_mul]
  exact mul_le_mul (hC s ⟨hs.1.le, hs.2⟩)
    (norm_integral_radialCutoffDeriv_div_mul_le hr hg n (ha.trans hs.1) hs.2) (norm_nonneg _)
    ((norm_nonneg _).trans (hC s ⟨hs.1.le, hs.2⟩))

/-- A weighted integral `w(s) ∫_{r < s} g dν` over sublevel sets is interval integrable in the
radius. -/
theorem intervalIntegrable_mul_setIntegral_lt (ha : 0 < a) (haR : a ≤ R)
    (hw : ContinuousOn w (Icc a R)) :
    IntervalIntegrable (fun s ↦ w s * ∫ y in {y | r y < s}, g y ∂ν) volume a R := by
  obtain ⟨C, hC⟩ := exists_norm_mul_integral_radialCutoffDeriv_div_mul_le hr hg ha haR hw
  have hlim : ∀ s ∈ Ι a R, Tendsto (fun n ↦ w s * ∫ y, radialCutoffDeriv n (r y / s) * g y ∂ν)
      atTop (𝓝 (w s * ∫ y in {y | r y < s}, g y ∂ν)) := fun s hs ↦ by
    rw [uIoc_of_le haR] at hs
    exact (tendsto_integral_radialCutoffDeriv_div_mul hr hg (ha.trans hs.1) hs.2).const_mul _
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Ι a R)) := ⟨by simp [uIoc_of_le haR]⟩
  refine Integrable.of_bound (C := C) (aestronglyMeasurable_of_tendsto_ae
    (μ := volume.restrict (Ι a R)) atTop
    (fun n ↦ (intervalIntegrable_mul_integral_radialCutoffDeriv_div_mul hr hg n ha haR
      hw).def'.aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_uIoc hlim))
    (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_)
  exact le_of_tendsto (hlim s hs).norm (Eventually.of_forall fun n ↦ hC n s hs)

/-- The weighted cut-off integrals over an interval of radii converge to the weighted integral
over the same interval of the integrals over the sublevel sets `{r < s}`. -/
theorem tendsto_intervalIntegral_mul_integral_radialCutoffDeriv_div_mul (ha : 0 < a)
    (haR : a ≤ R) (hw : ContinuousOn w (Icc a R)) :
    Tendsto (fun n ↦ ∫ s in a..R, w s * ∫ y, radialCutoffDeriv n (r y / s) * g y ∂ν) atTop
      (𝓝 (∫ s in a..R, w s * ∫ y in {y | r y < s}, g y ∂ν)) := by
  obtain ⟨C, hC⟩ := exists_norm_mul_integral_radialCutoffDeriv_div_mul_le hr hg ha haR hw
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (Eventually.of_forall fun n ↦ (intervalIntegrable_mul_integral_radialCutoffDeriv_div_mul
      hr hg n ha haR hw).def'.aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ae_of_all _ (hC n)) intervalIntegrable_const
    (ae_of_all _ fun s hs ↦ ?_)
  rw [uIoc_of_le haR] at hs
  exact (tendsto_integral_radialCutoffDeriv_div_mul hr hg (ha.trans hs.1) hs.2).const_mul _

omit [MeasurableSpace Y] hr hg in
/-- The inner integral over the radii `s ∈ (a, b]` with `s > r y` in
`TauCeti.intervalIntegral_mul_setIntegral_lt_eq_sub`, by the fundamental theorem of calculus. -/
private theorem setIntegral_indicator_lt_mul {F F' : ℝ → ℝ} {b : ℝ} {y : Y} (hab : a ≤ b)
    (hF : ∀ s ∈ Icc a b, HasDerivAt F (F' s) s) (hF' : IntegrableOn F' (Icc a b))
    (hy : r y < b) :
    ∫ s in Ioc a b, {y | r y < s}.indicator (fun y ↦ F' s * g y) y = F b * g y -
      {y | r y < a}.indicator (fun y ↦ F a * g y) y -
      {y | a ≤ r y ∧ r y < b}.indicator (fun y ↦ F (r y) * g y) y := by
  have hT {c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) : ∫ s in Ioc c b, F' s = F b - F c := by
    rw [← intervalIntegral.integral_of_le hcb]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hF s ?_)
      (IntegrableOn.intervalIntegrable (hF'.mono_set ?_)) <;>
      rw [uIcc_of_le hcb] at *
    exacts [⟨hac.trans hs.1, hs.2⟩, Icc_subset_Icc_left hac]
  have hfy : (fun s ↦ {y | r y < s}.indicator (fun y ↦ F' s * g y) y) =
      (Ioi (r y)).indicator fun s ↦ F' s * g y := by
    ext s
    by_cases h : r y < s
    · rw [indicator_of_mem (by exact h), indicator_of_mem (by exact h)]
    · rw [indicator_of_notMem (by exact h), indicator_of_notMem (by exact h)]
  rw [hfy, setIntegral_indicator measurableSet_Ioi, integral_mul_const]
  rcases lt_or_ge (r y) a with hya | hya
  · rw [inter_eq_left.2 (show Ioc a b ⊆ Ioi (r y) from fun s hs ↦ hya.trans hs.1), hT le_rfl hab,
      indicator_of_mem (by exact hya), indicator_of_notMem (by exact fun h ↦ hya.not_ge h.1)]
    ring
  · have : Ioc a b ∩ Ioi (r y) = Ioc (r y) b := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hya.trans_lt h.1, h.2⟩, h.1⟩⟩
    rw [this, hT hya hy.le, indicator_of_notMem (by exact hya.not_gt),
      indicator_of_mem (by exact ⟨hya, hy⟩)]
    ring

omit hg in
/-- **Integration by parts in the radius.** For `F` with an integrable derivative `F'` on `[a, b]`
and `g` integrable over `{r < b}`,

`∫_a^b F'(s) (∫_{r < s} g dν) ds
  = F(b) ∫_{r < b} g dν - F(a) ∫_{r < a} g dν - ∫_{a ≤ r < b} F(r) g dν`. -/
theorem intervalIntegral_mul_setIntegral_lt_eq_sub [SFinite ν] {F F' : ℝ → ℝ} {b : ℝ} (hab : a ≤ b)
    (hF : ∀ s ∈ Icc a b, HasDerivAt F (F' s) s) (hF' : IntegrableOn F' (Icc a b))
    (hg : IntegrableOn g {y | r y < b} ν) :
    ∫ s in a..b, F' s * ∫ y in {y | r y < s}, g y ∂ν =
      F b * ∫ y in {y | r y < b}, g y ∂ν - F a * ∫ y in {y | r y < a}, g y ∂ν -
        ∫ y in {y | a ≤ r y ∧ r y < b}, F (r y) * g y ∂ν := by
  have hlt (s : ℝ) : MeasurableSet {y | r y < s} := measurableSet_lt hr measurable_const
  have hann : MeasurableSet {y | a ≤ r y ∧ r y < b} := hr measurableSet_Ico
  -- The integrand of the double integral.
  set f : ℝ → Y → ℝ := fun s ↦ {y | r y < s}.indicator fun y ↦ F' s * g y
  have hf : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (ν.restrict {y | r y < b})) := by
    have h : Integrable (fun z : ℝ × Y ↦ F' z.1 * g z.2)
        ((volume.restrict (Ioc a b)).prod (ν.restrict {y | r y < b})) :=
      (hF'.mono_set Ioc_subset_Icc_self).mul_prod hg
    exact h.indicator (s := {z : ℝ × Y | r z.2 < z.1})
      (measurableSet_lt (hr.comp measurable_snd) measurable_fst)
  have hinner := fun y ↦ setIntegral_indicator_lt_mul (r := r) (g := g) (y := y) hab hF hF'
  have hinner' : {y | a ≤ r y ∧ r y < b}.indicator (fun y ↦ F (r y) * g y)
      =ᵐ[ν.restrict {y | r y < b}] fun y ↦ F b * g y -
        {y | r y < a}.indicator (fun y ↦ F a * g y) y - ∫ s in Ioc a b, f s y := by
    filter_upwards [ae_restrict_mem (hlt b)] with y hy
    rw [hinner y hy]
    ring
  have hsub (s : ℝ) (hs : s ≤ b) : {y | r y < s} ∩ {y | r y < b} = {y | r y < s} :=
    inter_eq_left.2 fun y hy ↦ hy.trans_le hs
  have hann' : {y | a ≤ r y ∧ r y < b} ∩ {y | r y < b} = {y | a ≤ r y ∧ r y < b} :=
    inter_eq_left.2 fun y hy ↦ hy.2
  have hdouble : ∫ s in a..b, F' s * ∫ y in {y | r y < s}, g y ∂ν =
      ∫ y in {y | r y < b}, (∫ s in Ioc a b, f s y) ∂ν := by
    rw [intervalIntegral.integral_of_le hab, ← integral_integral_swap hf]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [integral_indicator (hlt s), Measure.restrict_restrict (hlt s), hsub s hs.2,
      integral_const_mul]
  have hgb : Integrable (fun y ↦ F b * g y) (ν.restrict {y | r y < b}) := hg.const_mul _
  have hga : Integrable ({y | r y < a}.indicator fun y ↦ F a * g y) (ν.restrict {y | r y < b}) :=
    (hg.const_mul _).indicator (hlt a)
  have hT' : Integrable (fun y ↦ ∫ s in Ioc a b, f s y) (ν.restrict {y | r y < b}) :=
    hf.integral_prod_right
  have key := integral_congr_ae hinner'
  rw [integral_indicator hann, Measure.restrict_restrict hann, hann',
    integral_sub (hgb.sub' hga) hT', integral_sub hgb hga, integral_indicator (hlt a),
    Measure.restrict_restrict (hlt a), hsub a hab,
    integral_const_mul, integral_const_mul] at key
  rw [hdouble, key]
  ring

end TauCeti
