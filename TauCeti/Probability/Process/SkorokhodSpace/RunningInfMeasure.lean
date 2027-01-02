/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.Data.ENNReal.Operations
import TauCeti.MeasureTheory.Measure.Stieltjes.InverseClock

/-!
# The Stieltjes measure of minus the running infimum

For a real càdlàg path `x` on `ℝ≥0` with running infimum `I t = inf_{s ≤ t} x s`, the function `-I`
is nondecreasing and right-continuous. This file studies its Stieltjes measure
`TauCeti.Cadlag.runningInfMeasure x`, the measure `d(-I)` on `ℝ≥0` with mass `I s - I t` on `(s, t]`
and no mass at `0`.

Let `T a` be the first-passage time of `x` below the level `-a`
(`TauCeti.Cadlag.firstPassageBelow`). Since `T` is the right-continuous inverse of `-I`, the measure
`d(-I)` is the image under `T` of Lebesgue measure on the levels `a ≥ -x 0` which the path passes,
and `∫ g d(-I) = ∫ g (T a) da`. The path equals its running infimum at every time `T a`, so `d(-I)`
is carried by the times at which it does, the zeros of the reflected path `x - I`. This
holds for every path. If `x` has no negative jumps, then `I` is continuous and `d(-I)` has no atoms.

For a spectrally positive Lévy process (`TauCeti.IsSpectrallyPositive`), that is, one without
negative jumps which is not a subordinator, `-I` is a local time at `0` of the reflected process
(`TauCeti.IsSpectrallyPositive.runningInf_isLocalTime`), and `d(-I)` is the corresponding measure on
the time axis. For a subordinator, `-I` is almost surely constant and `d(-I)` vanishes.

## Main declarations

* `TauCeti.Cadlag.runningInfMeasure`: the Stieltjes measure `d(-I)`.
* `TauCeti.Cadlag.eq_runningInfMeasure_of_measure_Ioc`: it is the only measure with mass `I s - I t`
  on `(s, t]` and no mass at `0`.
* `TauCeti.Cadlag.map_firstPassageBelow`, `TauCeti.Cadlag.lintegral_runningInfMeasure`: the image of
  Lebesgue measure under `T`, and the substitution formula.
* `TauCeti.Cadlag.ae_reflected_eq_zero`: `d(-I)` is carried by the zeros of `x - I`.
* `TauCeti.Cadlag.exists_reflected_eq_zero_of_runningInf_lt`: `I` decreases only at these zeros.
* `TauCeti.Cadlag.nullSingletonClass_runningInfMeasure`: `d(-I)` has no atoms when `I` is
  continuous.
* `TauCeti.Cadlag.measurable_runningInfMeasure`: `d(-I)` is a random measure.
* `TauCeti.Cadlag.setOf_lt_neg_runningInf_ae_eq_Ioi`: if `T a` is finite, then up to one time, `-I`
  exceeds `a` exactly after `T a`.

## References

* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, §VII.1 (for the dual process `-X`).
* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter 0, Proposition 4.9 (for the substitution formula).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

/-- The Stieltjes measure `d(-I)` on `ℝ≥0` of minus the running infimum `I t = inf_{s ≤ t} x s` of a
real càdlàg path `x`. It gives mass `I s - I t` to `(s, t]` for `s ≤ t`, and no mass to `{0}`. -/
noncomputable def runningInfMeasure (x : Cadlag ℝ) : Measure ℝ≥0 :=
  stieltjesMeasureOfMono fun t ↦ -runningInf x t

variable (x : Cadlag ℝ)

/-- The measure `runningInfMeasure x` is the Stieltjes measure of `-runningInf x`. -/
theorem runningInfMeasure_def :
    runningInfMeasure x = stieltjesMeasureOfMono fun t ↦ -runningInf x t := (rfl)

private theorem monotone_neg_runningInf : Monotone fun t ↦ -runningInf x t :=
  x.antitone_runningInf.neg

private theorem isRightContinuous_neg_runningInf :
    IsRightContinuous fun t ↦ -runningInf x t := by
  simpa only [← negPath_apply] using (negPath (runningInf x)).isCadlag.isRightContinuous

instance : IsLocallyFiniteMeasure (runningInfMeasure x) := by
  rw [runningInfMeasure_def]
  infer_instance

/-- The measure `d(-I)` gives mass `I s - I t` to the interval `(s, t]`, which is `0` for
`t ≤ s`. -/
@[simp] theorem runningInfMeasure_Ioc (s t : ℝ≥0) :
    runningInfMeasure x (Ioc s t) = ENNReal.ofReal (runningInf x s - runningInf x t) := by
  rw [runningInfMeasure_def, x.monotone_neg_runningInf.stieltjesMeasureOfMono_Ioc
    x.isRightContinuous_neg_runningInf, neg_sub_neg]

/-- The measure `d(-I)` gives mass `x 0 - I t` to the interval `[0, t]`. -/
@[simp] theorem runningInfMeasure_Iic (t : ℝ≥0) :
    runningInfMeasure x (Iic t) = ENNReal.ofReal (x 0 - runningInf x t) := by
  rw [runningInfMeasure_def, x.monotone_neg_runningInf.stieltjesMeasureOfMono_Iic
    x.isRightContinuous_neg_runningInf, neg_sub_neg, bot_eq_zero', runningInf_zero]

/-- The mass of a time `t` for `d(-I)` is the size of the jump of the running infimum at `t`. At
`t = 0` it is `0`. -/
@[simp] theorem runningInfMeasure_singleton (t : ℝ≥0) :
    runningInfMeasure x {t} = ENNReal.ofReal (leftLim (runningInf x) t - runningInf x t) := by
  have hlim : leftLim (fun t ↦ -runningInf x t) t = -leftLim (runningInf x) t := by
    simpa only [← negPath_apply] using leftLim_negPath (runningInf x) t
  rw [runningInfMeasure_def,
    x.monotone_neg_runningInf.stieltjesMeasureOfMono_singleton_of_forall_not_covBy
      x.isRightContinuous_neg_runningInf fun _ ↦ not_covBy_of_denselyOrdered, hlim, neg_sub_neg]

/-- The measure `d(-I)` gives no mass to the time `0`, also when the running infimum has jumps. As a
`simp` lemma it takes precedence over `TauCeti.Cadlag.runningInfMeasure_singleton`, which would
leave a left limit at `0`. -/
@[simp high] theorem runningInfMeasure_singleton_zero : runningInfMeasure x {0} = 0 := by
  simp [leftLim_eq_of_isBot isBot_zero]

variable {x} in
/-- The measure `d(-I)` is the only measure on `ℝ≥0` that gives mass `I s - I t` to `(s, t]` for
`s < t` and no mass to `{0}`. -/
theorem eq_runningInfMeasure_of_measure_Ioc {μ : Measure ℝ≥0}
    (hμ : ∀ s t, s < t → μ (Ioc s t) = ENNReal.ofReal (runningInf x s - runningInf x t))
    (h0 : μ {0} = 0) : μ = runningInfMeasure x := by
  rw [runningInfMeasure_def]
  refine x.monotone_neg_runningInf.eq_stieltjesMeasureOfMono_of_measure_Ioc
    x.isRightContinuous_neg_runningInf (fun s t hst ↦ ?_) ?_
  · rw [hμ s t hst, neg_sub_neg]
  · rwa [botSet_eq_singleton_of_isBot isBot_bot]

variable {x} in
/-- If the running infimum is continuous, for instance if the path has no negative jumps
(`TauCeti.Cadlag.continuous_runningInf_of_forall_leftLim_le`), then `d(-I)` has no atoms. -/
theorem nullSingletonClass_runningInfMeasure (h : Continuous (runningInf x)) :
    NullSingletonClass (runningInfMeasure x) :=
  ⟨fun t ↦ by simp [h.continuousWithinAt.leftLim_eq]⟩

/-- The measure `d(-I)` depends measurably on the path. -/
theorem measurable_runningInfMeasure : Measurable runningInfMeasure :=
  measurable_stieltjesMeasureOfMono (X := fun t x ↦ -runningInf x t)
    (fun t ↦ (measurable_runningInf_apply t).neg) monotone_neg_runningInf
    isRightContinuous_neg_runningInf

/-- **The image of Lebesgue measure under first passage.** The levels `a ≥ -x 0` whose opposites the
path passes below, with Lebesgue measure, are mapped by the first-passage time `a ↦ T a` to the
measure `d(-I)`. -/
theorem map_firstPassageBelow :
    (volume.restrict {a | -x 0 ≤ a ∧ firstPassageBelow a x ≠ ⊤}).map
      (fun a ↦ (firstPassageBelow a x).toNNReal) = runningInfMeasure x := by
  let f := StieltjesFunction.ofMonotone x.monotone_neg_runningInf x.isRightContinuous_neg_runningInf
  have hf : ⇑f = fun t ↦ -runningInf x t := StieltjesFunction.coe_ofMonotone _ _
  -- The first-passage time below `-a` is the first time at which `-I` exceeds `a`.
  have hT (a : ℝ) : hittingAfter f (Ioi a) ⊥ = firstPassageBelow a x := by
    rw [← firstPassageBelow_runningInf, firstPassageBelow_eq_hittingAfter, hf, bot_eq_zero']
    exact (hittingAfter_comp (runningInf x) Neg.neg (Ioi a) 0).trans (by rw [neg_preimage, neg_Ioi])
  have hmeas : MeasurableSet {a | -x 0 ≤ a ∧ firstPassageBelow a x ≠ ⊤} :=
    measurableSet_Ici.inter
      ((measurableSet_singleton ⊤).compl.preimage x.monotone_firstPassageBelow.measurable)
  have hmap : (volume.restrict {a | -x 0 ≤ a ∧ hittingAfter f (Ioi a) ⊥ ≠ ⊤}).map
      (fun a ↦ (hittingAfter f (Ioi a) ⊥).untopA) = f.toMeasure := by
    have h0 : -x 0 = f ⊥ := by simp [hf]
    rw [h0]
    exact f.map_hittingAfter_Ioi
  simp only [hT] at hmap
  rw [runningInfMeasure_def, x.monotone_neg_runningInf.stieltjesMeasureOfMono_eq_toMeasure
    x.isRightContinuous_neg_runningInf]
  refine (Measure.map_congr ?_).trans hmap
  exact ae_restrict_of_forall_mem hmeas fun _ ha ↦ (ENNReal.untopA_eq_toNNReal ha.2).symm

/-- **Substitution of the first-passage time.** The integral of a nonnegative measurable function
`g` against `d(-I)` is the integral of `g (T a)` over the levels `a ≥ -x 0` whose opposites the path
passes below, where `T a` is the first-passage time below `-a`. -/
theorem lintegral_runningInfMeasure {g : ℝ≥0 → ℝ≥0∞} (hg : AEMeasurable g (runningInfMeasure x)) :
    ∫⁻ t, g t ∂runningInfMeasure x =
      ∫⁻ a in {a | -x 0 ≤ a ∧ firstPassageBelow a x ≠ ⊤}, g (firstPassageBelow a x).toNNReal := by
  rw [← map_firstPassageBelow] at hg ⊢
  exact lintegral_map' hg x.monotone_firstPassageBelow.measurable.ennreal_toNNReal.aemeasurable

/-- **The measure `d(-I)` is carried by the zeros of the reflected path**: for `d(-I)`-almost every
time `t`, the path equals its running infimum at `t`. -/
theorem ae_reflected_eq_zero : ∀ᵐ t ∂runningInfMeasure x, reflected x t = 0 := by
  rw [← map_firstPassageBelow]
  have hzero : MeasurableSet {t | reflected x t = 0} :=
    (measurable_reflected₂.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton 0)
  exact (ae_map_iff x.monotone_firstPassageBelow.measurable.ennreal_toNNReal.aemeasurable hzero).2
    (.of_forall fun a ↦ reflected_firstPassageBelow a x)

variable {x} in
/-- **The running infimum decreases only at zeros of the reflected path.** If the running infimum is
strictly smaller at `t` than at `s`, then the path equals its running infimum at some time of
`(s, t]`. This holds for every path, also when the running infimum jumps. -/
theorem exists_reflected_eq_zero_of_runningInf_lt {s t : ℝ≥0}
    (h : runningInf x t < runningInf x s) : ∃ u ∈ Ioc s t, reflected x u = 0 := by
  refine Measure.exists_mem_of_measure_ne_zero_of_ae ?_ (ae_restrict_of_ae x.ae_reflected_eq_zero)
  rw [runningInfMeasure_Ioc, ENNReal.ofReal_ne_zero_iff]
  exact sub_pos.2 h

variable {x} in
/-- **The times at which `-I` exceeds a level.** If the path passes below `-a`, then up to the
single time `T a`, the running infimum is below `-a` exactly at the times after `T a`. So the two
sets agree almost everywhere for every measure on `ℝ≥0` without atoms. -/
theorem setOf_lt_neg_runningInf_ae_eq_Ioi {a : ℝ} {μ : Measure ℝ≥0} [NullSingletonClass μ]
    (h : firstPassageBelow a x ≠ ⊤) :
    {t | a < -runningInf x t} =ᵐ[μ] Ioi (firstPassageBelow a x).toNNReal := by
  have hT := ENNReal.coe_toNNReal h
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [Measure.ae_ne μ (firstPassageBelow a x).toNNReal] with t ht
  refine ⟨fun hlt ↦ mem_Ioi.2 (lt_of_le_of_ne (ENNReal.coe_le_coe.1 ?_) ht.symm), fun hlt ↦ ?_⟩
  · exact hT ▸ firstPassageBelow_le_of_runningInf_lt x (lt_neg.1 hlt)
  · have hlt' : firstPassageBelow a x < t := hT ▸ ENNReal.coe_lt_coe.2 hlt
    exact lt_neg.1 (lt_of_not_ge fun h ↦ hlt'.not_ge (le_firstPassageBelow_of_le_runningInf x h))

end TauCeti.Cadlag
