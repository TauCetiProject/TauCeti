/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
public import TauCeti.MeasureTheory.Function.Lorentz
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.Data.Finset.Max
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lorentz.Fatou
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.ShiftedSuperlevel
import TauCeti.MeasureTheory.Measure.WithDensity.Trim
import TauCeti.Probability.Process.Adapted
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Weighted level-set and norm inequalities for Doob's maximal function

Let `ℱ` be a filtration indexed by a linear order, `n` a time with countably many times `j ≤ n` and
`u` a nonnegative process, measurable for `ℱ j` at each time `j ≤ n`, which is dominated by its
value at `n` in the sense of set integrals: `∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ` for every
`ℱ j`-measurable set `s` and `j ≤ n`. A nonnegative submartingale, and the norm of a Banach-valued
martingale, are the main examples. Let `w` be a nonnegative weight and `v j` an `ℱ j`-measurable
function whose integral over every `ℱ j`-measurable set dominates that of `w`. If the filtration is
σ-finite, the conditional expectations `v j = μ⁻[w | ℱ j]` are an example. Then for every threshold
`t`, with `A = {t < ⨆ j ≤ n, u j}`,

`t ∫_A w dμ ≤ ∫_A u n · (⨆ j ≤ n, v j) dμ`.

No integrability of `u` or `w`, and no finiteness of `μ`, is needed; the past before `n` may be
infinite. Taking `w = v = 1` gives the classical first-crossing inequality
`t μ(A) ≤ ∫_A u n dμ`, and by approximation of the threshold from below also
`t μ{t ≤ ⨆ j ≤ n, u j} ≤ ∫ u n dμ`.

The proof decomposes `A`, on each finite set of times, by the first time the threshold is
exceeded, and exhausts the past by finite sets of times.

Suppose also that `u j` has σ-finite support in `ℱ j` at each time `j < n`, that is, that `u j` is
finitely strongly measurable for the restriction of `μ` to `ℱ j`. On a σ-finite filtration every
adapted process is an example, and on an arbitrary filtration the norms of a martingale on a cover
are one. Then the same inequality holds for the truncated process `u - c`, which gives
`(t - c) ∫_A w dμ ≤ ∫ (u n - c) · (⨆ j ≤ n, v j) dμ` for every shift `c`. Integrating over the
threshold with the shift `c = (1 - 1 / p) t`
(`TauCeti.MeasureTheory.Integral.Lebesgue.ShiftedSuperlevel`) gives Doob's inequalities from the
input measure `(⨆ j ≤ n, v j) dμ` to the output measure `w dμ`: constant one from `Lᵖ` to weak
`Lᵖ` for `1 ≤ p < ∞`, constant `p / (p - 1)` on `Lᵖ` and on weak `Lᵖ` for `1 < p < ∞`, and constant
one on `L∞`. On a σ-finite filtration the weight `v j` may be the conditional expectation
`μ⁻[w | ℱ j]`. For `v = w = 1` these are the unweighted Doob inequalities. They hold for
Banach-valued martingales on a cover on every filtration, on an infinite measure space with an
unbounded past.

The `L∞` inequalities do not depend on first crossings. The bound at one level applies to the set
where a single `u j` exceeds the threshold, and there are countably many times `j ≤ n`. So the
inequality up to time `n` holds for every filtration indexed by a preorder with countably many times
`j ≤ n`, for instance a branching one, and the inequality over all times described next holds for
every countable preorder of times. Over all times each `u j` is compared with itself: an
`ℱ j`-measurable set that is null for `v j dμ` is null for `w dμ`. So there it suffices that each
`u j` be measurable for `ℱ j`; the domination of `u j` by later values and the σ-finiteness of its
support are not needed.

Replacing `⨆ j ≤ n, v j` by the larger density `⨆ j, v j` makes the input measure independent of
`n`. For a countable time set, the same four inequalities then hold with the same constants for the
supremum of the process over all times, in terms of the supremum of the norms of its values. At
finite exponents this follows by monotone convergence in `n`.

## Main declarations

* `TauCeti.mul_setLIntegral_lt_iSup_le_setLIntegral_mul`: the level-set inequality for a weight
  dominated by `v` on each conditioning level.
* `TauCeti.mul_setLIntegral_lt_iSup_le_setLIntegral_mul_condLExp`: the same with the conditional
  expectations of the weight, on a σ-finite filtration.
* `TauCeti.mul_measure_lt_iSup_le_setLIntegral`, `TauCeti.mul_measure_le_iSup_le_lintegral`: the
  unweighted inequality, and its form for the set where the supremum is at least `t`.
* `TauCeti.mul_setLIntegral_lt_iSup_enorm_le_setLIntegral_mul_condLExp`: the weighted inequality
  for the norms of a Banach-valued process whose earlier values are relative conditional
  expectations of its value at `n`.
* `TauCeti.tsub_mul_setLIntegral_lt_iSup_le_lintegral_tsub_mul`: the shifted level-set inequality.
* `TauCeti.eLpNorm_biSup_withDensity_le`, `TauCeti.eLorentzNorm_biSup_withDensity_le_eLpNorm`,
  `TauCeti.eLorentzNorm_biSup_withDensity_le`, `TauCeti.eLpNorm_top_biSup_withDensity_le`: the
  weighted strong, weak-type, weak-to-weak and `L∞` Doob inequalities.
* `TauCeti.eLpNorm_biSup_le`, `TauCeti.eLorentzNorm_biSup_le_eLpNorm`: the unweighted strong and
  weak-type inequalities for a dominated process.
* `TauCeti.eLpNorm_iSup_withDensity_le`, `TauCeti.eLorentzNorm_iSup_withDensity_le_eLpNorm`,
  `TauCeti.eLorentzNorm_iSup_withDensity_le`, `TauCeti.eLpNorm_top_iSup_withDensity_le`: the same
  four inequalities for the supremum over all times, from the input measure `(⨆ j, v j) dμ`. The
  last one holds for every process whose value at each time `j` is `ℱ j`-measurable.
* `TauCeti.tsub_mul_measure_lt_iSup_condLExp_le`: the shifted level-set inequality for the
  supremum over all times of the conditional expectations of a nonnegative function.
* `TauCeti.eLpNorm_biSup_condLExp_le`: the unweighted Doob inequality for the conditional
  expectations `μ⁻[w | ℱ j]` of an a.e. measurable function `w` with values in `[0, ∞]`.
* `TauCeti.eLpNorm_iSup_mem_condLExp_le`: the same over a finite set of times, for any linearly
  ordered time set, through the filtration sampled at those times.
* `TauCeti.lintegral_biSup_condLExp_rpow_le`, `TauCeti.lintegral_iSup_mem_condLExp_rpow_le`:
  Doob's inequality at the exponent `r / (r - 1)` conjugate to `r > 1`, for the conditional
  expectations of `g ^ (r - 1)`, as used in duality arguments.
* `TauCeti.MartingaleOnCover.eLpNorm_biSup_eNorm_withDensity_le` and its weak-type, weak-to-weak
  and `L∞` companions: the same for Banach-valued martingales on a cover, with the weight lifted to
  its conditional expectations.
* `TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_withDensity_le` and its weak-type and weak-to-weak
  companions: the weighted inequalities over all times for Banach-valued martingales on a cover,
  from the input measure `(⨆ j, μ⁻[w | ℱ j]) dμ`.
* `MeasureTheory.StronglyAdapted.eLpNorm_top_iSup_eNorm_withDensity_le`: the `L∞` inequality over
  all times from the same input measure, for the norms of any strongly adapted process.
* `TauCeti.MartingaleOnCover.eLpNorm_biSup_eNorm_le`,
  `TauCeti.MartingaleOnCover.eLorentzNorm_biSup_eNorm_le_eLpNorm`: the unweighted strong and
  weak-type Doob inequalities. The filtration need not be σ-finite.
* `TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_le`: the strong Doob inequality for the supremum
  over all times of a martingale on a cover, for a countable time set. The filtration need not be
  σ-finite.
* `TauCeti.MartingaleOnCover.rpow_mul_measure_le_eLpNorm_sub_rpow`: the weak maximal inequality for
  the error of approximating a martingale on a cover by the conditional expectations of an
  integrable function.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 3.2, pp. 174–177.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {u v : ι → Ω → ℝ≥0∞}
  {w : Ω → ℝ≥0∞} {n : ι}

section Preorder

variable [Preorder ι] {ℱ : Filtration ι m0}

/-- One crossing level: on an `ℱ j`-measurable set where `u j` is at least `t`, the weight is
controlled by the value at `n` against the dominating weight. -/
private theorem mul_setLIntegral_le_of_forall_le (hu : ∀ j ≤ n, Measurable[ℱ j] (u j))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    {j : ι} (hj : j ≤ n) {t : ℝ≥0∞} {r : Set Ω} (hr : MeasurableSet[ℱ j] r)
    (htr : ∀ ω ∈ r, t ≤ u j ω) :
    t * ∫⁻ ω in r, w ω ∂μ ≤ ∫⁻ ω in r, u n ω * ⨆ i ≤ n, v i ω ∂μ := by
  have hr' : MeasurableSet r := ℱ.le j r hr
  have hmeas (i : ι) (hi : i ≤ n) : Measurable (u i) := (hu i hi).mono (ℱ.le i) le_rfl
  -- Moving `r.indicator (v j)` across the set-integral domination of `u j` by `u n`.
  have hmul : ∫⁻ ω in r, v j ω * u j ω ∂μ ≤ ∫⁻ ω in r, v j ω * u n ω ∂μ := by
    rw [← lintegral_indicator hr', ← lintegral_indicator hr']
    simp_rw [indicator_mul_left]
    exact lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le (ℱ.le j)
      (hmeas j hj).aemeasurable (hmeas n le_rfl).aemeasurable ((hv j hj).indicator hr) (hsub j hj)
  calc t * ∫⁻ ω in r, w ω ∂μ ≤ t * ∫⁻ ω in r, v j ω ∂μ := mul_le_mul_right (hw j hj r hr) t
    _ = ∫⁻ ω in r, v j ω * t ∂μ := by
        rw [← lintegral_const_mul _ ((hv j hj).mono (ℱ.le j) le_rfl)]
        simp_rw [mul_comm]
    _ ≤ ∫⁻ ω in r, v j ω * u j ω ∂μ :=
        setLIntegral_mono' hr' fun ω hω ↦ mul_le_mul_right (htr ω hω) _
    _ ≤ ∫⁻ ω in r, v j ω * u n ω ∂μ := hmul
    _ ≤ ∫⁻ ω in r, u n ω * ⨆ i ≤ n, v i ω ∂μ := setLIntegral_mono' hr' fun ω _ ↦ by
        rw [mul_comm]
        gcongr
        exact le_iSup₂ (f := fun i (_ : i ≤ n) ↦ v i ω) j hj

/-- **One level in `L∞`.** In the setting of `TauCeti.eLpNorm_top_biSup_withDensity_le`, the value
of `u` at a single time `j ≤ n` has `L∞(w dμ)` norm at most the `L∞((⨆ i ≤ n, v i) dμ)` norm of
`u n`. -/
private theorem eLpNorm_top_withDensity_le_of_le [Countable (Iic n)]
    (hu : ∀ j ≤ n, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    {j : ι} (hj : j ≤ n) :
    eLpNorm (u j) ∞ (μ.withDensity w) ≤
      eLpNorm (u n) ∞ (μ.withDensity fun ω ↦ ⨆ i ≤ n, v i ω) := by
  have hum (i : ι) (hi : i ≤ n) : Measurable[ℱ i] (u i) := (hu i hi).measurable
  refine eLpNorm_top_le_of_forall_tsub_mul_measure_lt_le
    ((hum j hj).mono (ℱ.le j) le_rfl).aemeasurable fun t c ↦ ?_
  have hr : MeasurableSet[ℱ j] {ω | t < u j ω} := measurableSet_lt measurable_const (hum j hj)
  have hun : Measurable fun ω ↦ u n ω - c :=
    ((hum n le_rfl).mono (ℱ.le n) le_rfl).sub measurable_const
  rw [withDensity_apply _ (ℱ.le j _ hr),
    lintegral_withDensity_eq_lintegral_mul _ ((measurable_biSup_le hv).mono (ℱ.le n) le_rfl) hun]
  -- The truncated process `u - c` is at least `t - c` where `u j` exceeds `t`.
  have h := mul_setLIntegral_le_of_forall_le (u := fun i ω ↦ u i ω - c) (t := t - c)
    (fun i hi ↦ (hum i hi).sub measurable_const)
    (fun i hi _ hs ↦ MeasureTheory.setLIntegral_tsub_le_of_forall_setLIntegral_le (ℱ.le i)
      (hu i hi) (hsub i hi) c hs) hv hw hj hr fun _ hω ↦ tsub_le_tsub_right hω.le c
  exact h.trans <| (setLIntegral_le_lintegral _ _).trans_eq <|
    lintegral_congr fun _ ↦ mul_comm _ _

/-- **Weighted Doob inequality in `L∞`.** For a filtration indexed by a preorder with countably many
times `j ≤ n`, let `u` be a nonnegative process. At each time `j ≤ n`, let `u j` be finitely
strongly measurable for the restriction of the measure to `ℱ j`, which on a σ-finite filtration
means `ℱ j`-measurable, and let its integral over every `ℱ j`-measurable set be at most that of
`u n`. Let the `ℱ j`-measurable functions `v j` dominate the weight `w` in the same sense. Then the
running supremum of `u` up to `n` has `L∞(w dμ)` norm at most the `L∞((⨆ j ≤ n, v j) dμ)` norm of
`u n`. The weight may vanish on a set of positive measure. -/
theorem eLpNorm_top_biSup_withDensity_le [Countable (Iic n)]
    (hu : ∀ j ≤ n, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, u j ω) ∞ (μ.withDensity w) ≤
      eLpNorm (u n) ∞ (μ.withDensity fun ω ↦ ⨆ j ≤ n, v j ω) := by
  have h (ω : Ω) : ⨆ j ≤ n, u j ω = ⨆ j : Iic n, u j ω := by
    simp only [iSup_subtype, mem_Iic]
  simp_rw [h]
  -- The bound holds at each of the countably many times `j ≤ n`.
  rw [eLpNorm_top_iSup_eq_iSup_eLpNorm_top fun j : Iic n ↦
    ((hu j j.property).measurable.mono (ℱ.le j) le_rfl).aemeasurable]
  exact iSup_le fun j ↦ eLpNorm_top_withDensity_le_of_le hu hsub hv hw j.property

/-- **Weighted inequality in `L∞` over all times.** For a filtration indexed by a countable
preorder, let `u` be a nonnegative process whose value `u j` is measurable for `ℱ j` at each time
`j`, and let `w` be a weight whose integral over every `ℱ j`-measurable set is at most that of
`v j`. Then the supremum of `u` over all times has `L∞(w dμ)` norm at most the supremum over `n` of
the `L∞((⨆ j, v j) dμ)` norms of `u n`. The set integrals of `u` need not increase in time, the
`v j` need not be measurable and the filtration need not be σ-finite. -/
theorem eLpNorm_top_iSup_withDensity_le [Countable ι] (hu : ∀ j, Measurable[ℱ j] (u j))
    (hw : ∀ j, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ) :
    eLpNorm (fun ω ↦ ⨆ j, u j ω) ∞ (μ.withDensity w) ≤
      ⨆ n, eLpNorm (u n) ∞ (μ.withDensity fun ω ↦ ⨆ j, v j ω) := by
  rw [eLpNorm_top_iSup_eq_iSup_eLpNorm_top fun j ↦ ((hu j).mono (ℱ.le j) le_rfl).aemeasurable]
  refine iSup_mono fun n ↦ ?_
  -- The seminorm of `u n` only depends on the measures of the sets in `ℱ n`.
  have hle : (μ.withDensity w).trim (ℱ.le n) ≤
      (μ.withDensity fun ω ↦ ⨆ j, v j ω).trim (ℱ.le n) := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs, withDensity_apply _ (ℱ.le n s hs),
      withDensity_apply _ (ℱ.le n s hs)]
    exact (hw n s hs).trans (lintegral_mono fun ω ↦ le_iSup (fun j ↦ v j ω) n)
  have hun : StronglyMeasurable[ℱ n] (u n) := (hu n).stronglyMeasurable
  exact (eLpNorm_trim (ℱ.le n) hun).symm.trans_le
    ((eLpNorm_mono_measure _ hle).trans_eq (eLpNorm_trim (ℱ.le n) hun))

/-- **Weighted inequality in `L∞` over all times for the norms of a process.** On a σ-finite
filtration indexed by a countable preorder, the supremum over all times of the norms of a strongly
adapted process, for instance of a Banach-valued martingale on a cover, has `L∞(w dμ)` norm at most
the supremum of the `L∞` norms of its values for the measure with density `⨆ j, μ⁻[w | ℱ j]`. -/
theorem _root_.MeasureTheory.StronglyAdapted.eLpNorm_top_iSup_eNorm_withDensity_le [Countable ι]
    [SigmaFiniteFiltration μ ℱ] {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {f : ι → Ω → E} (hf : StronglyAdapted ℱ f) (w : Ω → ℝ≥0∞) :
    eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) ∞ (μ.withDensity w) ≤
      ⨆ n, eLpNorm (f n) ∞ (μ.withDensity fun ω ↦ ⨆ j, μ⁻[w | ℱ j] ω) := by
  have h := eLpNorm_top_iSup_withDensity_le (fun j ↦ (hf j).eNorm)
    (fun j _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge)
  simpa only [eLpNorm_eNorm _ hf.stronglyMeasurable.aestronglyMeasurable] using h

namespace MartingaleOnCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ι → Ω → E}

/-- **Weighted Doob inequality in `L∞` for Banach-valued martingales.** On a σ-finite filtration
indexed by a preorder with countably many times `j ≤ n`, the running supremum up to `n` of the norms
of a martingale on a cover has `L∞(w dμ)` norm at most the `L∞` norm of its value at `n` for the
measure with density `⨆ j ≤ n, μ⁻[w | ℱ j]`. -/
theorem eLpNorm_top_biSup_eNorm_withDensity_le [Countable (Iic n)] [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) (w : Ω → ℝ≥0∞) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) ∞ (μ.withDensity w) ≤
      eLpNorm (f n) ∞ (μ.withDensity fun ω ↦ ⨆ j ≤ n, μ⁻[w | ℱ j] ω) := by
  rw [← eLpNorm_eNorm _ (hf.stronglyAdapted.stronglyMeasurable (i := n)).aestronglyMeasurable]
  exact eLpNorm_top_biSup_withDensity_le (u := fun j ω ↦ ‖f j ω‖ₑ)
    (fun j _ ↦ hf.finStronglyMeasurable_eNorm j) (fun _ hj _ hs ↦ hf.setLIntegral_eNorm_le hj hs)
    (fun _ _ ↦ measurable_condLExp _ _ _)
    (fun j _ _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge)

end MartingaleOnCover

/-- For the unit weight on a σ-finite filtration, the lifted weight `⨆ j ≤ n, μ⁻[1 | ℱ j]` is one,
so that with `MeasureTheory.withDensity_one` the input measure is `μ` itself. -/
@[simp]
theorem biSup_condLExp_one [SigmaFiniteFiltration μ ℱ] (ω : Ω) :
    ⨆ j ≤ n, μ⁻[(1 : Ω → ℝ≥0∞) | ℱ j] ω = 1 := by
  simp_rw [condLExp_one (ℱ.le _) μ, Pi.one_apply]
  exact biSup_const (nonempty_Iic (a := n))

/-- With unit weights, the input measure `(⨆ j ≤ n, 1) dμ` is `μ` itself. -/
private theorem withDensity_biSup_one : μ.withDensity (fun _ ↦ ⨆ j ≤ n, (1 : ℝ≥0∞)) = μ := by
  have hone : (fun _ : Ω ↦ ⨆ j, ⨆ (_ : j ≤ n), (1 : ℝ≥0∞)) = 1 :=
    funext fun _ ↦ biSup_const (nonempty_Iic (a := n))
  rw [hone, withDensity_one]

/-- On a σ-finite filtration, conditional expectations of nonnegative functions are finitely
strongly measurable for the restrictions of the measure. -/
private theorem finStronglyMeasurable_condLExp [SigmaFiniteFiltration μ ℱ] (w : Ω → ℝ≥0∞) (j : ι) :
    FinStronglyMeasurable (μ⁻[w | ℱ j]) (μ.trim (ℱ.le j)) :=
  (measurable_condLExp (ℱ j) μ w).stronglyMeasurable.finStronglyMeasurable _

end Preorder

variable [LinearOrder ι] {ℱ : Filtration ι m0}

/-- The level-set inequality over a finite set of times, localized to a set that is measurable
at each of these times. -/
private theorem mul_setLIntegral_inter_biUnion_le (hu : ∀ j ≤ n, Measurable[ℱ j] (u j))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    (t : ℝ≥0∞) (S : Finset ι) (hS : ∀ j ∈ S, j ≤ n) (r : Set Ω)
    (hr : ∀ j ∈ S, MeasurableSet[ℱ j] r) :
    t * ∫⁻ ω in r ∩ ⋃ j ∈ S, {ω | t < u j ω}, w ω ∂μ ≤
      ∫⁻ ω in r ∩ ⋃ j ∈ S, {ω | t < u j ω}, u n ω * ⨆ i ≤ n, v i ω ∂μ := by
  induction S using Finset.induction_on_min generalizing r with
  | empty => simp
  | insert a S ha ih =>
    -- Split according to whether the first time `a` already exceeds the threshold.
    have haS : ∀ j ∈ S, j ≤ n := fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)
    have han : a ≤ n := hS a (Finset.mem_insert_self a S)
    have hra : MeasurableSet[ℱ a] r := hr a (Finset.mem_insert_self a S)
    have hUa : MeasurableSet[ℱ a] {ω | t < u a ω} := measurableSet_lt measurable_const (hu a han)
    have hsplit : r ∩ ⋃ j ∈ insert a S, {ω | t < u j ω} =
        (r ∩ {ω | t < u a ω}) ∪ ((r \ {ω | t < u a ω}) ∩ ⋃ j ∈ S, {ω | t < u j ω}) := by
      ext ω
      simp only [Finset.mem_insert, mem_inter_iff, mem_iUnion, mem_ofPred_eq, mem_union,
        mem_sdiff, exists_prop, exists_eq_or_imp]
      tauto
    have hdisj : Disjoint (r ∩ {ω | t < u a ω})
        ((r \ {ω | t < u a ω}) ∩ ⋃ j ∈ S, {ω | t < u j ω}) :=
      disjoint_left.2 fun ω h₁ h₂ ↦ h₂.1.2 h₁.2
    have hmeas : MeasurableSet ((r \ {ω | t < u a ω}) ∩ ⋃ j ∈ S, {ω | t < u j ω}) :=
      (ℱ.le a _ (hra.diff hUa)).inter <| Finset.measurableSet_biUnion S fun j hj ↦
        ℱ.le j _ (measurableSet_lt measurable_const (hu j (haS j hj)))
    rw [hsplit, lintegral_union hmeas hdisj, lintegral_union hmeas hdisj, mul_add]
    gcongr
    · exact mul_setLIntegral_le_of_forall_le hu hsub hv hw han (hra.inter hUa)
        fun ω hω ↦ hω.2.le
    · exact ih haS _ fun j hj ↦ ℱ.mono (ha j hj).le _ (hra.diff hUa)

/-- **Weighted level-set inequality for Doob's maximal function.** Let the filtration be indexed by
a linear order with countably many times `j ≤ n`, and let `u` be a nonnegative process, measurable
for `ℱ j` at each time `j ≤ n`, whose integral over every `ℱ j`-measurable set is at most that of
`u n`. If the `ℱ j`-measurable function `v j` dominates the weight `w` in the same sense, then the
`w`-measure of the set where the running supremum of `u` up to `n` exceeds `t` is controlled by
`u n` against the supremum of the `v j`. -/
theorem mul_setLIntegral_lt_iSup_le_setLIntegral_mul [Countable (Iic n)]
    (hu : ∀ j ≤ n, Measurable[ℱ j] (u j))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    (t : ℝ≥0∞) :
    t * ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, w ω ∂μ ≤
      ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, u n ω * ⨆ j ≤ n, v j ω ∂μ := by
  -- Exhaust the crossing set by its traces on the finite sets of times `≤ n`.
  set A : Finset (Iic n) → Set Ω := fun S ↦ ⋃ j ∈ S, {ω | t < u j ω}
  have hA : {ω | t < ⨆ j ≤ n, u j ω} = ⋃ S, A S := by
    refine Eq.trans ?_ (iUnion_eq_iUnion_finset fun j : Iic n ↦ {ω | t < u j ω})
    ext ω
    simp only [mem_ofPred_eq, lt_iSup_iff, mem_iUnion, Subtype.exists, mem_Iic, exists_prop]
  have hdir : Directed (· ⊆ ·) A :=
    Monotone.directed_le fun _ _ h ↦ biUnion_subset_biUnion_left (Finset.coe_subset.2 h)
  rw [hA, setLIntegral_iUnion_of_directed _ hdir, ENNReal.mul_iSup]
  refine iSup_le fun S ↦ ?_
  have h := mul_setLIntegral_inter_biUnion_le hu hsub hv hw t (S.image Subtype.val)
    (Finset.forall_mem_image.2 fun i _ ↦ i.property) univ
    fun _ _ ↦ MeasurableSet.univ
  rw [univ_inter, Finset.set_biUnion_finset_image] at h
  exact h.trans (lintegral_mono_set (subset_iUnion A S))

/-- **Weighted level-set inequality with conditional weights.** For a process `u` as in
`TauCeti.mul_setLIntegral_lt_iSup_le_setLIntegral_mul`, on a σ-finite filtration with countably many
times `j ≤ n`, every weight `w` may be lifted to the supremum of its conditional expectations
`μ⁻[w | ℱ j]` over the times `j ≤ n`. -/
theorem mul_setLIntegral_lt_iSup_le_setLIntegral_mul_condLExp [Countable (Iic n)]
    [SigmaFiniteFiltration μ ℱ] (hu : ∀ j ≤ n, Measurable[ℱ j] (u j))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (w : Ω → ℝ≥0∞) (t : ℝ≥0∞) :
    t * ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, w ω ∂μ ≤
      ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, u n ω * ⨆ j ≤ n, μ⁻[w | ℱ j] ω ∂μ :=
  mul_setLIntegral_lt_iSup_le_setLIntegral_mul hu hsub (fun _ _ ↦ measurable_condLExp _ _ _)
    (fun j _ _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge) t

/-- **Doob's first-crossing inequality.** Let the filtration be indexed by a linear order with
countably many times `j ≤ n`, and let `u` be a nonnegative process, measurable for `ℱ j` at each
time `j ≤ n`, whose integral over every `ℱ j`-measurable set is at most that of `u n`. Then `t`
times the measure of the set where the running supremum of `u` up to `n` exceeds `t` is at most the
integral of `u n` over that set. -/
theorem mul_measure_lt_iSup_le_setLIntegral [Countable (Iic n)]
    (hu : ∀ j ≤ n, Measurable[ℱ j] (u j))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (t : ℝ≥0∞) :
    t * μ {ω | t < ⨆ j ≤ n, u j ω} ≤ ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, u n ω ∂μ := by
  have h := mul_setLIntegral_lt_iSup_le_setLIntegral_mul (w := 1) (v := fun _ _ ↦ 1) hu hsub
    (fun _ _ ↦ measurable_const) (fun _ _ _ _ ↦ le_rfl) t
  have hone : ⨆ j, ⨆ (_ : j ≤ n), (1 : ℝ≥0∞) = 1 := biSup_const (nonempty_Iic (a := n))
  simpa only [Pi.one_apply, setLIntegral_one, hone, mul_one] using h

/-- **Doob's first-crossing inequality for the set where the supremum reaches the threshold.** Let
the filtration be indexed by a linear order with countably many times `j ≤ n`. For a process `u` as
in `TauCeti.mul_measure_lt_iSup_le_setLIntegral`, measurable for `ℱ j` at each time `j ≤ n` and
dominated by `u n` in set integrals, `t` times the measure of the set where the running supremum of
`u` up to `n` is at least `t` is at most the integral of `u n`. The supremum need not be attained.
-/
theorem mul_measure_le_iSup_le_lintegral [Countable (Iic n)]
    (hu : ∀ j ≤ n, Measurable[ℱ j] (u j))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (t : ℝ≥0∞) :
    t * μ {ω | t ≤ ⨆ j ≤ n, u j ω} ≤ ∫⁻ ω, u n ω ∂μ :=
  -- Compare with the sets where the supremum exceeds a level `s < t`.
  ENNReal.mul_le_of_forall_lt fun s hs _ hb ↦
    (mul_le_mul_right (hb.le.trans (measure_mono fun _ hω ↦ hs.trans_le hω)) s).trans <|
      (mul_measure_lt_iSup_le_setLIntegral hu hsub s).trans (setLIntegral_le_lintegral _ _)

/-- **Weighted level-set inequality for Banach-valued martingales.** On a σ-finite filtration
indexed by a linear order with countably many times `j ≤ n`, let `f` be a process with values in a
Banach space, strongly measurable for `ℱ j` at each time `j ≤ n`, whose value `f j` at each time
`j < n` is a relative conditional expectation of `f n` on `ℱ j`. Then the norms of `f` satisfy the
weighted level-set inequality, with the weight lifted to the supremum of its conditional
expectations. `f n` need not be integrable, nor σ-integrable over the `ℱ j`. -/
theorem mul_setLIntegral_lt_iSup_enorm_le_setLIntegral_mul_condLExp [Countable (Iic n)]
    [SigmaFiniteFiltration μ ℱ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ι → Ω → E} (hf : ∀ j ≤ n, StronglyMeasurable[ℱ j] (f j))
    (hcond : ∀ j < n, IsRelativeCondExp (ℱ.le j) μ (f n) (f j)) (w : Ω → ℝ≥0∞) (t : ℝ≥0∞) :
    t * ∫⁻ ω in {ω | t < ⨆ j ≤ n, ‖f j ω‖ₑ}, w ω ∂μ ≤
      ∫⁻ ω in {ω | t < ⨆ j ≤ n, ‖f j ω‖ₑ}, ‖f n ω‖ₑ * ⨆ j ≤ n, μ⁻[w | ℱ j] ω ∂μ :=
  mul_setLIntegral_lt_iSup_le_setLIntegral_mul_condLExp (u := fun j ω ↦ ‖f j ω‖ₑ)
    (fun j hj ↦ (hf j hj).eNorm)
    (fun j hj _ hs ↦ by
      rcases hj.eq_or_lt with rfl | hlt
      · exact le_rfl
      · simpa only [ENNReal.rpow_one] using (hcond j hlt).setLIntegral_eNorm_rpow_le
          ((hf n le_rfl).mono (ℱ.le n)).aestronglyMeasurable hs le_rfl) w t

/-- A process that is `ℱ n`-measurable at `n` and finitely strongly measurable before `n` is adapted
up to `n`. -/
private theorem measurable_of_forall_lt (hn : Measurable[ℱ n] (u n))
    (hu : ∀ j < n, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j))) (j : ι) (hj : j ≤ n) :
    Measurable[ℱ j] (u j) := by
  rcases hj.eq_or_lt with rfl | hlt
  exacts [hn, (hu j hlt).measurable]

/-- **Shifted weighted level-set inequality.** In the setting of
`TauCeti.mul_setLIntegral_lt_iSup_le_setLIntegral_mul`, let `u j` be finitely strongly measurable
for the restriction of the measure to `ℱ j` at each time `j < n`; on a σ-finite filtration this
means `ℱ j`-measurable. Then every height `t` and every shift `c` satisfy
`(t - c) ∫_{t < ⨆ j ≤ n, u j} w dμ ≤ ∫ (u n - c) · (⨆ j ≤ n, v j) dμ`, with truncated
subtraction. Optimizing the shift gives Doob's inequalities with the constant `p / (p - 1)` between
the two weighted measures. -/
theorem tsub_mul_setLIntegral_lt_iSup_le_lintegral_tsub_mul [Countable (Iic n)]
    (hn : Measurable[ℱ n] (u n)) (hu : ∀ j < n, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    (t c : ℝ≥0∞) :
    (t - c) * ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, w ω ∂μ ≤
      ∫⁻ ω, (u n ω - c) * ⨆ j ≤ n, v j ω ∂μ := by
  rcases le_or_gt t c with htc | hct
  · simp [tsub_eq_zero_of_le htc]
  -- The level-set inequality for the truncated process `u - c` at the height `t - c`.
  have hsub' (j : ι) (hj : j ≤ n) (s : Set Ω) (hs : MeasurableSet[ℱ j] s) :
      ∫⁻ ω in s, (u j ω - c) ∂μ ≤ ∫⁻ ω in s, (u n ω - c) ∂μ := by
    rcases hj.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact MeasureTheory.setLIntegral_tsub_le_of_forall_setLIntegral_le (ℱ.le j) (hu j hlt)
        (hsub j hj) c hs
  have h := mul_setLIntegral_lt_iSup_le_setLIntegral_mul (u := fun j ω ↦ u j ω - c)
    (fun j hj ↦ (measurable_of_forall_lt hn hu j hj).sub measurable_const) hsub' hv hw (t - c)
  have hset : {ω | t < ⨆ j ≤ n, u j ω} ⊆ {ω | t - c < ⨆ j ≤ n, (u j ω - c)} := fun ω hω ↦ by
    obtain ⟨j, hj, htj⟩ : ∃ j, j ≤ n ∧ t < u j ω := by
      simpa only [mem_ofPred_eq, lt_iSup_iff, exists_prop] using hω
    exact (((ENNReal.cancel_of_ne hct.ne_top).tsub_lt_tsub_iff_right hct.le).2 htj).trans_le
      (le_iSup₂ (f := fun j (_ : j ≤ n) ↦ u j ω - c) j hj)
  calc (t - c) * ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, w ω ∂μ
      ≤ (t - c) * ∫⁻ ω in {ω | t - c < ⨆ j ≤ n, (u j ω - c)}, w ω ∂μ :=
        mul_le_mul_right (lintegral_mono_set hset) _
    _ ≤ ∫⁻ ω in {ω | t - c < ⨆ j ≤ n, (u j ω - c)}, (u n ω - c) * ⨆ j ≤ n, v j ω ∂μ := h
    _ ≤ ∫⁻ ω, (u n ω - c) * ⨆ j ≤ n, v j ω ∂μ := setLIntegral_le_lintegral _ _

/-- The inequality of `TauCeti.tsub_mul_setLIntegral_lt_iSup_le_lintegral_tsub_mul`, written with
the output measure `w dμ` and the input measure `(⨆ j ≤ n, v j) dμ`. -/
private theorem tsub_mul_withDensity_lt_iSup_le [Countable (Iic n)] (hn : Measurable[ℱ n] (u n))
    (hu : ∀ j < n, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    (t c : ℝ≥0∞) :
    (t - c) * μ.withDensity w {ω | t < ⨆ j ≤ n, u j ω} ≤
      ∫⁻ ω, (u n ω - c) ∂μ.withDensity fun ω ↦ ⨆ j ≤ n, v j ω := by
  have hun : Measurable fun ω ↦ u n ω - c := (hn.mono (ℱ.le n) le_rfl).sub measurable_const
  rw [withDensity_apply _ (measurableSet_lt measurable_const
      ((measurable_biSup_le (measurable_of_forall_lt hn hu)).mono (ℱ.le n) le_rfl)),
    lintegral_withDensity_eq_lintegral_mul _ ((measurable_biSup_le hv).mono (ℱ.le n) le_rfl) hun]
  exact (tsub_mul_setLIntegral_lt_iSup_le_lintegral_tsub_mul hn hu hsub hv hw t c).trans_eq
    (lintegral_congr fun ω ↦ mul_comm _ _)

/-- **Weighted Doob inequality in `Lᵖ`.** In the setting of
`TauCeti.tsub_mul_setLIntegral_lt_iSup_le_lintegral_tsub_mul` and for `1 < p < ∞`, the running
supremum up to `n` of the process `u` has `Lᵖ(w dμ)` norm at most `p / (p - 1)` times the
`Lᵖ((⨆ j ≤ n, v j) dμ)` norm of `u n`. -/
theorem eLpNorm_biSup_withDensity_le [Countable (Iic n)] (hn : Measurable[ℱ n] (u n))
    (hu : ∀ j < n, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, u j ω) (ENNReal.ofReal p) (μ.withDensity w) ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (u n) (ENNReal.ofReal p) (μ.withDensity fun ω ↦ ⨆ j ≤ n, v j ω) :=
  eLpNorm_le_of_forall_tsub_mul_measure_lt_le hp
    ((measurable_biSup_le (measurable_of_forall_lt hn hu)).mono (ℱ.le n) le_rfl).aemeasurable
    (tsub_mul_withDensity_lt_iSup_le hn hu hsub hv hw)

/-- **Weighted weak-type Doob inequality.** In the setting of
`TauCeti.tsub_mul_setLIntegral_lt_iSup_le_lintegral_tsub_mul` and for `1 ≤ p < ∞`, the running
supremum up to `n` of the process `u` has weak `Lᵖ(w dμ)` norm at most the
`Lᵖ((⨆ j ≤ n, v j) dμ)` norm of `u n`. -/
theorem eLorentzNorm_biSup_withDensity_le_eLpNorm [Countable (Iic n)] (hn : Measurable[ℱ n] (u n))
    (hu : ∀ j < n, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    {p : ℝ} (hp : 1 ≤ p) :
    eLorentzNorm (fun ω ↦ ⨆ j ≤ n, u j ω) (ENNReal.ofReal p) ∞ (μ.withDensity w) ≤
      eLpNorm (u n) (ENNReal.ofReal p) (μ.withDensity fun ω ↦ ⨆ j ≤ n, v j ω) :=
  eLorentzNorm_top_le_eLpNorm_of_forall_tsub_mul_measure_lt_le hp
    ((measurable_biSup_le (measurable_of_forall_lt hn hu)).mono (ℱ.le n) le_rfl).aemeasurable
    (tsub_mul_withDensity_lt_iSup_le hn hu hsub hv hw)

/-- **Weighted Doob inequality in weak `Lᵖ`.** In the setting of
`TauCeti.tsub_mul_setLIntegral_lt_iSup_le_lintegral_tsub_mul` and for `1 < p < ∞`, the running
supremum up to `n` of the process `u` has weak `Lᵖ(w dμ)` norm at most `p / (p - 1)` times the weak
`Lᵖ((⨆ j ≤ n, v j) dμ)` norm of `u n`. -/
theorem eLorentzNorm_biSup_withDensity_le [Countable (Iic n)] (hn : Measurable[ℱ n] (u n))
    (hu : ∀ j < n, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    {p : ℝ} (hp : 1 < p) :
    eLorentzNorm (fun ω ↦ ⨆ j ≤ n, u j ω) (ENNReal.ofReal p) ∞ (μ.withDensity w) ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLorentzNorm (u n) (ENNReal.ofReal p) ∞ (μ.withDensity fun ω ↦ ⨆ j ≤ n, v j ω) :=
  eLorentzNorm_top_le_of_forall_tsub_mul_measure_lt_le hp
    ((measurable_biSup_le (measurable_of_forall_lt hn hu)).mono (ℱ.le n) le_rfl).aemeasurable
    (tsub_mul_withDensity_lt_iSup_le hn hu hsub hv hw)

/-- **Doob's inequality in `Lᵖ` for a dominated process.** Let the filtration be indexed by a linear
order with countably many times `j ≤ n`, and let `u` be a nonnegative process, measurable for `ℱ n`
at time `n`, whose integral over every `ℱ j`-measurable set is at most that of `u n` for `j ≤ n`. At
each time `j < n`, let `u j` be finitely strongly measurable for the restriction of the measure to
`ℱ j`, which on a σ-finite filtration means `ℱ j`-measurable. For `1 < p < ∞`, the running supremum
of `u` up to `n` has `Lᵖ` norm at most `p / (p - 1)` times that of `u n`. -/
theorem eLpNorm_biSup_le [Countable (Iic n)] (hn : Measurable[ℱ n] (u n))
    (hu : ∀ j < n, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, u j ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (u n) (ENNReal.ofReal p) μ := by
  have h := eLpNorm_biSup_withDensity_le (v := fun _ _ ↦ 1) (w := 1) hn hu hsub
    (fun _ _ ↦ measurable_const) (fun _ _ _ _ ↦ le_rfl) hp
  rwa [withDensity_one, withDensity_biSup_one] at h

/-- **Doob's weak-type inequality for a dominated process.** In the setting of
`TauCeti.eLpNorm_biSup_le` and for `1 ≤ p < ∞`, the running supremum of `u` up to `n` has weak `Lᵖ`
norm at most the `Lᵖ` norm of `u n`. -/
theorem eLorentzNorm_biSup_le_eLpNorm [Countable (Iic n)] (hn : Measurable[ℱ n] (u n))
    (hu : ∀ j < n, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    {p : ℝ} (hp : 1 ≤ p) :
    eLorentzNorm (fun ω ↦ ⨆ j ≤ n, u j ω) (ENNReal.ofReal p) ∞ μ ≤
      eLpNorm (u n) (ENNReal.ofReal p) μ := by
  have h := eLorentzNorm_biSup_withDensity_le_eLpNorm (v := fun _ _ ↦ 1) (w := 1) hn hu hsub
    (fun _ _ ↦ measurable_const) (fun _ _ _ _ ↦ le_rfl) hp
  rwa [withDensity_one, withDensity_biSup_one] at h

/-- The shifted level-set inequality up to time `n` with the all-time input measure
`(⨆ j, v j) dμ`, whose density need not be adapted. -/
private theorem tsub_mul_withDensity_lt_biSup_le_iSup [Countable ι]
    (hu : ∀ j, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ i j, i ≤ j → ∀ s, MeasurableSet[ℱ i] s →
      ∫⁻ ω in s, u i ω ∂μ ≤ ∫⁻ ω in s, u j ω ∂μ)
    (hv : ∀ j, Measurable[ℱ j] (v j))
    (hw : ∀ j, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    (n : ι) (t c : ℝ≥0∞) :
    (t - c) * μ.withDensity w {ω | t < ⨆ j ≤ n, u j ω} ≤
      ∫⁻ ω, (u n ω - c) ∂μ.withDensity fun ω ↦ ⨆ j, v j ω :=
  (tsub_mul_withDensity_lt_iSup_le (hu n).measurable (fun j _ ↦ hu j) (fun j hj ↦ hsub j n hj)
    (fun j _ ↦ hv j) (fun j _ ↦ hw j) t c).trans <|
    lintegral_mono' (withDensity_mono <| ae_of_all _ fun _ ↦ iSup₂_le_iSup _ _) le_rfl

/-- **Weighted Doob inequality in `Lᵖ` over all times.** For `1 < p < ∞` and a filtration indexed by
a countable linear order, let `u` be a nonnegative process with `∫⁻_s u i ≤ ∫⁻_s u j` for `i ≤ j`
and every `ℱ i`-measurable set `s`, such as a nonnegative submartingale. At each time `j`, let `u j`
be finitely strongly measurable for the restriction of the measure to `ℱ j`, which on a σ-finite
filtration means `ℱ j`-measurable. Let the `ℱ j`-measurable functions `v j` dominate the weight `w`
in set integrals over the `ℱ j`-measurable sets. The supremum of `u` over all times has `Lᵖ(w dμ)`
norm at most `p / (p - 1)` times the supremum over `n` of the `Lᵖ((⨆ j, v j) dμ)` norms of `u n`. -/
theorem eLpNorm_iSup_withDensity_le [Countable ι]
    (hu : ∀ j, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ i j, i ≤ j → ∀ s, MeasurableSet[ℱ i] s →
      ∫⁻ ω in s, u i ω ∂μ ≤ ∫⁻ ω in s, u j ω ∂μ)
    (hv : ∀ j, Measurable[ℱ j] (v j))
    (hw : ∀ j, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ j, u j ω) (ENNReal.ofReal p) (μ.withDensity w) ≤
      ENNReal.ofReal (p / (p - 1)) *
        ⨆ n, eLpNorm (u n) (ENNReal.ofReal p) (μ.withDensity fun ω ↦ ⨆ j, v j ω) := by
  have hU (n : ι) : AEMeasurable (fun ω ↦ ⨆ j ≤ n, u j ω) (μ.withDensity w) :=
    ((measurable_biSup_le fun j _ ↦ (hu j).measurable).mono (ℱ.le n) le_rfl).aemeasurable
  rw [eLpNorm_iSup_eq_iSup_eLpNorm_biSup_le hU, ENNReal.mul_iSup]
  exact iSup_mono fun n ↦ eLpNorm_le_of_forall_tsub_mul_measure_lt_le hp (hU n)
    (tsub_mul_withDensity_lt_biSup_le_iSup hu hsub hv hw n)

/-- **Weighted weak-type Doob inequality over all times.** In the setting of
`TauCeti.eLpNorm_iSup_withDensity_le`, for `1 ≤ p < ∞`, the supremum over all times of the process
`u` has weak `Lᵖ(w dμ)` norm at most the supremum over `n` of the `Lᵖ((⨆ j, v j) dμ)` norms of
`u n`. -/
theorem eLorentzNorm_iSup_withDensity_le_eLpNorm [Countable ι]
    (hu : ∀ j, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ i j, i ≤ j → ∀ s, MeasurableSet[ℱ i] s →
      ∫⁻ ω in s, u i ω ∂μ ≤ ∫⁻ ω in s, u j ω ∂μ)
    (hv : ∀ j, Measurable[ℱ j] (v j))
    (hw : ∀ j, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    {p : ℝ} (hp : 1 ≤ p) :
    eLorentzNorm (fun ω ↦ ⨆ j, u j ω) (ENNReal.ofReal p) ∞ (μ.withDensity w) ≤
      ⨆ n, eLpNorm (u n) (ENNReal.ofReal p) (μ.withDensity fun ω ↦ ⨆ j, v j ω) := by
  have hU (n : ι) : AEMeasurable (fun ω ↦ ⨆ j ≤ n, u j ω) (μ.withDensity w) :=
    ((measurable_biSup_le fun j _ ↦ (hu j).measurable).mono (ℱ.le n) le_rfl).aemeasurable
  rw [eLorentzNorm_iSup_eq_iSup_eLorentzNorm_biSup_le hU]
  exact iSup_mono fun n ↦ eLorentzNorm_top_le_eLpNorm_of_forall_tsub_mul_measure_lt_le hp (hU n)
    (tsub_mul_withDensity_lt_biSup_le_iSup hu hsub hv hw n)

/-- **Weighted Doob inequality in weak `Lᵖ` over all times.** In the setting of
`TauCeti.eLpNorm_iSup_withDensity_le`, for `1 < p < ∞`, the supremum over all times of the process
`u` has weak `Lᵖ(w dμ)` norm at most `p / (p - 1)` times the supremum over `n` of the weak
`Lᵖ((⨆ j, v j) dμ)` norms of `u n`. -/
theorem eLorentzNorm_iSup_withDensity_le [Countable ι]
    (hu : ∀ j, FinStronglyMeasurable (u j) (μ.trim (ℱ.le j)))
    (hsub : ∀ i j, i ≤ j → ∀ s, MeasurableSet[ℱ i] s →
      ∫⁻ ω in s, u i ω ∂μ ≤ ∫⁻ ω in s, u j ω ∂μ)
    (hv : ∀ j, Measurable[ℱ j] (v j))
    (hw : ∀ j, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    {p : ℝ} (hp : 1 < p) :
    eLorentzNorm (fun ω ↦ ⨆ j, u j ω) (ENNReal.ofReal p) ∞ (μ.withDensity w) ≤
      ENNReal.ofReal (p / (p - 1)) *
        ⨆ n, eLorentzNorm (u n) (ENNReal.ofReal p) ∞ (μ.withDensity fun ω ↦ ⨆ j, v j ω) := by
  have hU (n : ι) : AEMeasurable (fun ω ↦ ⨆ j ≤ n, u j ω) (μ.withDensity w) :=
    ((measurable_biSup_le fun j _ ↦ (hu j).measurable).mono (ℱ.le n) le_rfl).aemeasurable
  rw [eLorentzNorm_iSup_eq_iSup_eLorentzNorm_biSup_le hU, ENNReal.mul_iSup]
  exact iSup_mono fun n ↦ eLorentzNorm_top_le_of_forall_tsub_mul_measure_lt_le hp (hU n)
    (tsub_mul_withDensity_lt_biSup_le_iSup hu hsub hv hw n)

/-- **Shifted level-set inequality for a generated nonnegative martingale.** On a σ-finite
filtration indexed by a countable linear order, the supremum over all times of the conditional
expectations `μ⁻[h | ℱ j]` of a nonnegative function `h` satisfies
`(t - c) μ {t < ⨆ j, μ⁻[h | ℱ j]} ≤ ∫ (h - c) dμ` for every height `t` and every shift `c`, with
truncated subtraction. No measurability or integrability of `h` is needed. Through
`TauCeti.eLpNorm_le_of_forall_tsub_mul_measure_lt_le` and its weak-type companions this gives
Doob's inequalities for the maximal function `⨆ j, μ⁻[h | ℱ j]` in terms of `h` itself. -/
theorem tsub_mul_measure_lt_iSup_condLExp_le [Countable ι] [SigmaFiniteFiltration μ ℱ]
    (h : Ω → ℝ≥0∞) (t c : ℝ≥0∞) :
    (t - c) * μ {ω | t < ⨆ j, μ⁻[h | ℱ j] ω} ≤ ∫⁻ ω, (h ω - c) ∂μ := by
  -- Exhaust the times by the running suprema up to `n`.
  have hS : {ω | t < ⨆ j, μ⁻[h | ℱ j] ω} = ⋃ n, {ω | t < ⨆ j ≤ n, μ⁻[h | ℱ j] ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, lt_iSup_iff, exists_prop]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, j, le_rfl, hj⟩, fun ⟨_, j, _, hj⟩ ↦ ⟨j, hj⟩⟩
  have hmono : Monotone fun n ↦ {ω | t < ⨆ j ≤ n, μ⁻[h | ℱ j] ω} := fun n n' hn ω hω ↦ by
    simp only [mem_ofPred_eq, lt_iSup_iff, exists_prop] at hω ⊢
    obtain ⟨j, hj, hjt⟩ := hω
    exact ⟨j, hj.trans hn, hjt⟩
  rw [hS, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  -- Up to `n`, apply the shifted inequality to the martingale generated by `h` with unit weight.
  have hn := tsub_mul_setLIntegral_lt_iSup_le_lintegral_tsub_mul (μ := μ) (ℱ := ℱ) (n := n)
    (u := fun j ↦ μ⁻[h | ℱ j]) (v := fun _ _ ↦ 1) (w := 1)
    (measurable_condLExp _ _ _) (fun j _ ↦ finStronglyMeasurable_condLExp h j)
    (fun j hj s hs ↦ by
      rw [setLIntegral_condLExp (ℱ.le j) μ h hs,
        setLIntegral_condLExp (ℱ.le n) μ h (ℱ.mono hj _ hs)])
    (fun _ _ ↦ measurable_const) (fun _ _ _ _ ↦ le_rfl) t c
  have hone : (⨆ j ≤ n, (1 : ℝ≥0∞)) = 1 := biSup_const (nonempty_Iic (a := n))
  simp only [Pi.one_apply, setLIntegral_one, hone, mul_one] at hn
  -- Truncation preserves the domination of `μ⁻[h | ℱ n]` by `h` in set integrals.
  have htsub := MeasureTheory.setLIntegral_tsub_le_of_forall_setLIntegral_le (ℱ.le n)
    (finStronglyMeasurable_condLExp h n) (fun s hs ↦ (setLIntegral_condLExp (ℱ.le n) μ h hs).le) c
    MeasurableSet.univ
  rw [Measure.restrict_univ] at htsub
  exact hn.trans htsub

/-- **Doob's inequality for conditional expectations of a nonnegative function.** For `1 < p < ∞`
and an a.e. measurable function `w` with values in `[0, ∞]`, the running supremum up to `n` of its
conditional expectations `μ⁻[w | ℱ j]` has `Lᵖ` seminorm at most `p / (p - 1)` times that of `w`, on
a σ-finite filtration indexed by a linear order with countably many times `j ≤ n`. -/
theorem eLpNorm_biSup_condLExp_le [Countable (Iic n)] [SigmaFiniteFiltration μ ℱ]
    (hw : AEMeasurable w μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, μ⁻[w | ℱ j] ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm w (ENNReal.ofReal p) μ := by
  have h := eLpNorm_biSup_le (μ := μ) (ℱ := ℱ) (n := n) (u := fun j ↦ μ⁻[w | ℱ j])
    (measurable_condLExp _ _ _) (fun j _ ↦ finStronglyMeasurable_condLExp w j)
    (fun j hj s hs ↦ by
      rw [setLIntegral_condLExp (ℱ.le j) μ w hs,
        setLIntegral_condLExp (ℱ.le n) μ w (ℱ.mono hj _ hs)]) hp
  exact h.trans (mul_le_mul_right (MeasureTheory.eLpNorm_condLExp_le (ℱ.le n) hw
    (ENNReal.one_le_ofReal.2 hp.le)) _)

/-- **Doob's inequality over a finite set of times.** For `1 < p < ∞` and an a.e. measurable
function `w` with values in `[0, ∞]`, the maximum over a finite set `s` of times of the conditional
expectations `μ⁻[w | ℱ i]` has `Lᵖ` seminorm at most `p / (p - 1)` times that of `w`, on a σ-finite
filtration indexed by a linear order. The time set need not be countable: Doob's inequality is
applied to the filtration sampled at the times of `s`. -/
theorem eLpNorm_iSup_mem_condLExp_le [SigmaFiniteFiltration μ ℱ] (s : Finset ι)
    (hw : AEMeasurable w μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ i ∈ s, μ⁻[w | ℱ i] ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm w (ENNReal.ofReal p) μ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hτ : Monotone ((↑) : s → ι) := Subtype.val_monotone _
  refine le_of_eq_of_le (congrArg (eLpNorm · (ENNReal.ofReal p) μ) (funext fun ω ↦ ?_))
    (eLpNorm_biSup_condLExp_le (μ := μ) (ℱ := ℱ.comp hτ)
      (n := ⟨s.max' hs, s.max'_mem hs⟩) hw hp)
  simp only [Filtration.comp_apply]
  exact (s.iSup_le_max'_eq hs fun i ↦ μ⁻[w | ℱ i] ω).symm

/-- **Doob's inequality at the conjugate exponent.** On a σ-finite filtration indexed by a linear
order with countably many times `j ≤ n`, for `1 < r` and an a.e. measurable `g`, the running
supremum up to `n` of the conditional expectations of `g ^ (r - 1)` satisfies
`‖⨆ j ≤ n, E[g ^ (r - 1) | ℱ j]‖_{r / (r - 1)} ≤ r ‖g‖ᵣ ^ (r - 1)`, written with integrals. The
constant `r` is Doob's constant at the exponent `r / (r - 1)`. -/
theorem lintegral_biSup_condLExp_rpow_le [Countable (Iic n)] [SigmaFiniteFiltration μ ℱ]
    {r : ℝ} (hr : 1 < r) {g : Ω → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ ω, (⨆ j ≤ n, μ⁻[fun ω ↦ g ω ^ (r - 1) | ℱ j] ω) ^ (r / (r - 1)) ∂μ) ^
        ((r - 1) / r) ≤ ENNReal.ofReal r * (∫⁻ ω, g ω ^ r ∂μ) ^ ((r - 1) / r) := by
  have hrr : r.HolderConjugate (r / (r - 1)) := (Real.holderConjugate_iff_eq_conjExponent hr).2 rfl
  have hp0 : ENNReal.ofReal (r / (r - 1)) ≠ 0 := (ENNReal.ofReal_pos.2 hrr.symm.pos).ne'
  have hW : AEMeasurable (fun ω ↦ g ω ^ (r - 1)) μ := hg.pow_const _
  have hM : Measurable fun ω ↦ ⨆ j ≤ n, μ⁻[fun ω ↦ g ω ^ (r - 1) | ℱ j] ω :=
    (measurable_biSup_condLExp _ _).mono (ℱ.le n) le_rfl
  -- The conjugate power of `g ^ (r - 1)` is `g ^ r`.
  have hpow : ∫⁻ ω, (g ω ^ (r - 1)) ^ (r / (r - 1)) ∂μ = ∫⁻ ω, g ω ^ r ∂μ :=
    lintegral_congr fun ω ↦ by rw [← ENNReal.rpow_mul, hrr.sub_one_mul_conj]
  have hp : (ENNReal.ofReal (r / (r - 1))).toReal = r / (r - 1) :=
    ENNReal.toReal_ofReal hrr.symm.nonneg
  -- Doob's inequality at the exponent `r / (r - 1)`, whose conjugate exponent is `r`.
  calc _ = eLpNorm (fun ω ↦ ⨆ j ≤ n, μ⁻[fun ω ↦ g ω ^ (r - 1) | ℱ j] ω)
        (ENNReal.ofReal (r / (r - 1))) μ := by
        rw [eLpNorm_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top hM.aemeasurable, hp, one_div_div]
    _ ≤ ENNReal.ofReal r * eLpNorm (fun ω ↦ g ω ^ (r - 1)) (ENNReal.ofReal (r / (r - 1))) μ := by
        simpa only [← hrr.symm.conjugate_eq] using
          eLpNorm_biSup_condLExp_le (μ := μ) (ℱ := ℱ) (n := n) hW hrr.symm.lt
    _ = _ := by rw [eLpNorm_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top hW, hp, hpow, one_div_div]

/-- **Doob's inequality at the conjugate exponent over a finite set of times.** On a σ-finite
filtration indexed by a linear order, for `1 < r` and an a.e. measurable `g`, the maximum over a
finite set `s` of times of the conditional expectations of `g ^ (r - 1)` satisfies
`‖⨆ i ∈ s, E[g ^ (r - 1) | ℱ i]‖_{r / (r - 1)} ≤ r ‖g‖ᵣ ^ (r - 1)`, written with integrals. The time
set need not be countable. -/
theorem lintegral_iSup_mem_condLExp_rpow_le [SigmaFiniteFiltration μ ℱ] (s : Finset ι)
    {r : ℝ} (hr : 1 < r) {g : Ω → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ ω, (⨆ i ∈ s, μ⁻[fun ω ↦ g ω ^ (r - 1) | ℱ i] ω) ^ (r / (r - 1)) ∂μ) ^
        ((r - 1) / r) ≤ ENNReal.ofReal r * (∫⁻ ω, g ω ^ r ∂μ) ^ ((r - 1) / r) := by
  have hrr : r.HolderConjugate (r / (r - 1)) := (Real.holderConjugate_iff_eq_conjExponent hr).2 rfl
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ENNReal.zero_rpow_of_pos hrr.symm.pos,
      ENNReal.zero_rpow_of_pos (div_pos hrr.sub_one_pos hrr.pos)]
  have hτ : Monotone ((↑) : s → ι) := Subtype.val_monotone _
  refine le_of_eq_of_le (congrArg (· ^ ((r - 1) / r)) (lintegral_congr fun ω ↦
    congrArg (· ^ (r / (r - 1))) ?_)) (lintegral_biSup_condLExp_rpow_le (μ := μ)
      (ℱ := ℱ.comp hτ) (n := ⟨s.max' hs, s.max'_mem hs⟩) hr hg)
  simp only [Filtration.comp_apply]
  exact (s.iSup_le_max'_eq hs fun i ↦ μ⁻[fun ω ↦ g ω ^ (r - 1) | ℱ i] ω).symm

namespace MartingaleOnCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ι → Ω → E}

/-- **Weighted Doob inequality in `Lᵖ` for Banach-valued martingales.** For `1 < p < ∞`, the running
supremum up to `n` of the norms of a martingale on a cover over a σ-finite filtration indexed by a
linear order with countably many times `j ≤ n` has `Lᵖ(w dμ)` norm at most `p / (p - 1)` times the
`Lᵖ` norm of its value at `n` for the measure with density `⨆ j ≤ n, μ⁻[w | ℱ j]`. -/
theorem eLpNorm_biSup_eNorm_withDensity_le [Countable (Iic n)] [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) (w : Ω → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) (ENNReal.ofReal p) (μ.withDensity w) ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (f n) (ENNReal.ofReal p) (μ.withDensity fun ω ↦ ⨆ j ≤ n, μ⁻[w | ℱ j] ω) := by
  rw [← eLpNorm_eNorm _ (hf.stronglyAdapted.stronglyMeasurable (i := n)).aestronglyMeasurable]
  exact eLpNorm_biSup_withDensity_le (u := fun j ω ↦ ‖f j ω‖ₑ)
    (hf.stronglyAdapted n).eNorm (fun j _ ↦ hf.finStronglyMeasurable_eNorm j)
    (fun _ hj _ hs ↦ hf.setLIntegral_eNorm_le hj hs) (fun _ _ ↦ measurable_condLExp _ _ _)
    (fun j _ _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge) hp

/-- **Weighted weak-type Doob inequality for Banach-valued martingales.** For `1 ≤ p < ∞`, the
running supremum up to `n` of the norms of a martingale on a cover over a σ-finite filtration
indexed by a linear order with countably many times `j ≤ n` has weak `Lᵖ(w dμ)` norm at most the
`Lᵖ` norm of its value at `n` for the measure with density `⨆ j ≤ n, μ⁻[w | ℱ j]`. -/
theorem eLorentzNorm_biSup_eNorm_withDensity_le_eLpNorm [Countable (Iic n)]
    [SigmaFiniteFiltration μ ℱ] (hf : MartingaleOnCover f ℱ μ) (w : Ω → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    eLorentzNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) (ENNReal.ofReal p) ∞ (μ.withDensity w) ≤
      eLpNorm (f n) (ENNReal.ofReal p) (μ.withDensity fun ω ↦ ⨆ j ≤ n, μ⁻[w | ℱ j] ω) := by
  rw [← eLpNorm_eNorm _ (hf.stronglyAdapted.stronglyMeasurable (i := n)).aestronglyMeasurable]
  exact eLorentzNorm_biSup_withDensity_le_eLpNorm (u := fun j ω ↦ ‖f j ω‖ₑ)
    (hf.stronglyAdapted n).eNorm (fun j _ ↦ hf.finStronglyMeasurable_eNorm j)
    (fun _ hj _ hs ↦ hf.setLIntegral_eNorm_le hj hs) (fun _ _ ↦ measurable_condLExp _ _ _)
    (fun j _ _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge) hp

/-- **Weighted Doob inequality in weak `Lᵖ` for Banach-valued martingales.** For `1 < p < ∞`, the
running supremum up to `n` of the norms of a martingale on a cover over a σ-finite filtration
indexed by a linear order with countably many times `j ≤ n` has weak `Lᵖ(w dμ)` norm at most
`p / (p - 1)` times the weak `Lᵖ` norm of its value at `n` for the measure with density
`⨆ j ≤ n, μ⁻[w | ℱ j]`. -/
theorem eLorentzNorm_biSup_eNorm_withDensity_le [Countable (Iic n)] [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) (w : Ω → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    eLorentzNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) (ENNReal.ofReal p) ∞ (μ.withDensity w) ≤
      ENNReal.ofReal (p / (p - 1)) * eLorentzNorm (f n) (ENNReal.ofReal p) ∞
        (μ.withDensity fun ω ↦ ⨆ j ≤ n, μ⁻[w | ℱ j] ω) := by
  rw [← eLorentzNorm_eNorm (hf.stronglyAdapted.stronglyMeasurable (i := n)).aestronglyMeasurable]
  exact eLorentzNorm_biSup_withDensity_le (u := fun j ω ↦ ‖f j ω‖ₑ)
    (hf.stronglyAdapted n).eNorm (fun j _ ↦ hf.finStronglyMeasurable_eNorm j)
    (fun _ hj _ hs ↦ hf.setLIntegral_eNorm_le hj hs) (fun _ _ ↦ measurable_condLExp _ _ _)
    (fun j _ _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge) hp

/-- **Weighted Doob inequality in `Lᵖ` over all times for Banach-valued martingales.** For
`1 < p < ∞`, on a σ-finite filtration indexed by a countable linear order, the supremum over all
times of the norms of a martingale on a cover has `Lᵖ(w dμ)` norm at most `p / (p - 1)` times the
supremum of the `Lᵖ` norms of its values for the measure with density `⨆ j, μ⁻[w | ℱ j]`. -/
theorem eLpNorm_iSup_eNorm_withDensity_le [Countable ι] [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) (w : Ω → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) (ENNReal.ofReal p) (μ.withDensity w) ≤
      ENNReal.ofReal (p / (p - 1)) *
        ⨆ n, eLpNorm (f n) (ENNReal.ofReal p) (μ.withDensity fun ω ↦ ⨆ j, μ⁻[w | ℱ j] ω) := by
  have h := eLpNorm_iSup_withDensity_le hf.finStronglyMeasurable_eNorm
    (fun _ _ hij _ hs ↦ hf.setLIntegral_eNorm_le hij hs) (fun _ ↦ measurable_condLExp _ _ _)
    (fun j _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge) hp
  simpa only [eLpNorm_eNorm _ hf.stronglyAdapted.stronglyMeasurable.aestronglyMeasurable] using h

/-- **Weighted weak-type Doob inequality over all times for Banach-valued martingales.** For
`1 ≤ p < ∞`, on a σ-finite filtration indexed by a countable linear order, the supremum over all
times of the norms of a martingale on a cover has weak `Lᵖ(w dμ)` norm at most the supremum of the
`Lᵖ` norms of its values for the measure with density `⨆ j, μ⁻[w | ℱ j]`. -/
theorem eLorentzNorm_iSup_eNorm_withDensity_le_eLpNorm [Countable ι] [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) (w : Ω → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    eLorentzNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) (ENNReal.ofReal p) ∞ (μ.withDensity w) ≤
      ⨆ n, eLpNorm (f n) (ENNReal.ofReal p) (μ.withDensity fun ω ↦ ⨆ j, μ⁻[w | ℱ j] ω) := by
  have h := eLorentzNorm_iSup_withDensity_le_eLpNorm hf.finStronglyMeasurable_eNorm
    (fun _ _ hij _ hs ↦ hf.setLIntegral_eNorm_le hij hs) (fun _ ↦ measurable_condLExp _ _ _)
    (fun j _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge) hp
  simpa only [eLpNorm_eNorm _ hf.stronglyAdapted.stronglyMeasurable.aestronglyMeasurable] using h

/-- **Weighted Doob inequality in weak `Lᵖ` over all times for Banach-valued martingales.** For
`1 < p < ∞`, on a σ-finite filtration indexed by a countable linear order, the supremum over all
times of the norms of a martingale on a cover has weak `Lᵖ(w dμ)` norm at most `p / (p - 1)` times
the supremum of the weak `Lᵖ` norms of its values for the measure with density
`⨆ j, μ⁻[w | ℱ j]`. -/
theorem eLorentzNorm_iSup_eNorm_withDensity_le [Countable ι] [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) (w : Ω → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    eLorentzNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) (ENNReal.ofReal p) ∞ (μ.withDensity w) ≤
      ENNReal.ofReal (p / (p - 1)) * ⨆ n, eLorentzNorm (f n) (ENNReal.ofReal p) ∞
        (μ.withDensity fun ω ↦ ⨆ j, μ⁻[w | ℱ j] ω) := by
  have h := eLorentzNorm_iSup_withDensity_le hf.finStronglyMeasurable_eNorm
    (fun _ _ hij _ hs ↦ hf.setLIntegral_eNorm_le hij hs) (fun _ ↦ measurable_condLExp _ _ _)
    (fun j _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge) hp
  simpa only [eLorentzNorm_eNorm hf.stronglyAdapted.stronglyMeasurable.aestronglyMeasurable]
    using h

/-- **Doob's `Lᵖ` inequality for Banach-valued martingales on a cover.** For `1 < p < ∞` and a
filtration indexed by a linear order with countably many times `j ≤ n`, the running supremum up to
`n` of the norms of a martingale on a cover has `Lᵖ` norm at most `p / (p - 1)` times that of its
value at `n`. The measure may be infinite, the filtration need not be σ-finite and the past before
`n` may be unbounded. -/
theorem eLpNorm_biSup_eNorm_le [Countable (Iic n)] (hf : MartingaleOnCover f ℱ μ) {p : ℝ}
    (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (f n) (ENNReal.ofReal p) μ := by
  rw [← eLpNorm_eNorm _ (hf.stronglyAdapted.stronglyMeasurable (i := n)).aestronglyMeasurable]
  exact eLpNorm_biSup_le (u := fun j ω ↦ ‖f j ω‖ₑ) (hf.stronglyAdapted n).eNorm
    (fun j _ ↦ hf.finStronglyMeasurable_eNorm j) (fun _ hj _ hs ↦ hf.setLIntegral_eNorm_le hj hs) hp

/-- **Doob's `Lᵖ` inequality over all times.** For `1 < p < ∞` and a filtration indexed by a
countable linear order, the supremum over all times of the norms of a martingale on a cover has `Lᵖ`
norm at most `p / (p - 1)` times the supremum of the `Lᵖ` norms of its values. The filtration need
not be σ-finite. -/
theorem eLpNorm_iSup_eNorm_le [Countable ι] (hf : MartingaleOnCover f ℱ μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * ⨆ j, eLpNorm (f j) (ENNReal.ofReal p) μ := by
  rw [eLpNorm_iSup_eq_iSup_eLpNorm_biSup_le fun N ↦
    ((measurable_biSup_le fun j _ ↦ (hf.stronglyAdapted j).eNorm).mono
      (ℱ.le N) le_rfl).aemeasurable, ENNReal.mul_iSup]
  exact iSup_mono fun N ↦ hf.eLpNorm_biSup_eNorm_le hp

/-- **Doob's weak-type inequality for Banach-valued martingales on a cover.** For `1 ≤ p < ∞` and a
filtration indexed by a linear order with countably many times `j ≤ n`, the running supremum up to
`n` of the norms of a martingale on a cover has weak `Lᵖ` norm at most the `Lᵖ` norm of its value at
`n`. The filtration need not be σ-finite. -/
theorem eLorentzNorm_biSup_eNorm_le_eLpNorm [Countable (Iic n)] (hf : MartingaleOnCover f ℱ μ)
    {p : ℝ} (hp : 1 ≤ p) :
    eLorentzNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) (ENNReal.ofReal p) ∞ μ ≤
      eLpNorm (f n) (ENNReal.ofReal p) μ := by
  rw [← eLpNorm_eNorm _ (hf.stronglyAdapted.stronglyMeasurable (i := n)).aestronglyMeasurable]
  exact eLorentzNorm_biSup_le_eLpNorm (u := fun j ω ↦ ‖f j ω‖ₑ) (hf.stronglyAdapted n).eNorm
    (fun j _ ↦ hf.finStronglyMeasurable_eNorm j) (fun _ hj _ hs ↦ hf.setLIntegral_eNorm_le hj hs) hp

/-- **Weak maximal inequality for approximation by conditional expectations.** For `1 ≤ r < ∞`, on a
σ-finite filtration indexed by a linear order with countably many times `j ≤ n`, the `Lʳ` error of
approximating `f n` by an integrable `g` controls the measure of the event that the conditional
expectations of `g` miss `f` by more than `ε` at some time `j ≤ n`. -/
theorem rpow_mul_measure_le_eLpNorm_sub_rpow [Countable (Iic n)] [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) {g : Ω → E} (hg : Integrable g μ) {r : ℝ} (hr : 1 ≤ r) (ε : ℝ) :
    ENNReal.ofReal ε ^ r *
        μ {ω | ENNReal.ofReal ε < ⨆ j ≤ n, ‖f j ω - μ[g | ℱ j] ω‖ₑ} ≤
      eLpNorm (f n - g) (ENNReal.ofReal r) μ ^ r := by
  have hd := hf.sub (martingale_condExp g ℱ μ).martingaleOnCover
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hweak := rpow_mul_measure_le_eLorentzNorm_top_rpow (μ := μ)
    (f := fun ω ↦ ⨆ j ≤ n, ‖(f - fun j ↦ μ[g | ℱ j]) j ω‖ₑ) hr0 ε
  simp only [eNorm_eq_self, Pi.sub_apply] at hweak
  refine hweak.trans (ENNReal.rpow_le_rpow ?_ hr0.le)
  exact (hd.eLorentzNorm_biSup_eNorm_le_eLpNorm hr).trans <|
    ((hf.isRelativeCondExp le_rfl).sub hg.isRelativeCondExp_condExp
      (hf.sigmaIntegrable le_rfl) hg.sigmaIntegrable).eLpNorm_le (ENNReal.one_le_ofReal.2 hr)

end MartingaleOnCover

end TauCeti
