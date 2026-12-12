/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.MeasureTheory.Measure.WithDensity.Trim

/-!
# Weighted level-set inequality for Doob's maximal function

Let `ℱ` be a filtration indexed by a countable linear order, `n` a time and `u` a nonnegative
process, measurable for `ℱ j` at each time `j ≤ n`, which is dominated by its value at `n` in
the sense of set integrals: `∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ` for every
`ℱ j`-measurable set `s` and `j ≤ n`. A nonnegative submartingale, and the norm of a
Banach-valued martingale, are the main examples. Let `w` be a nonnegative weight and `v j` an
`ℱ j`-measurable function whose integral over every `ℱ j`-measurable set dominates that of `w`,
for instance the conditional expectation `μ⁻[w | ℱ j]`. Then for every threshold `t`, with
`A = {t < ⨆ j ≤ n, u j}`,

`t ∫_A w dμ ≤ ∫_A u n · (⨆ j ≤ n, v j) dμ`.

No integrability of `u` or `w`, and no finiteness of `μ`, is needed; the past before `n` may be
infinite. Taking `w = v = 1` gives the classical first-crossing inequality
`t μ(A) ≤ ∫_A u n dμ`. The weighted inequality is the input for Doob's inequalities from
`Lᵖ(⨆ j ≤ n, μ⁻[w | ℱ j] dμ)` to `Lᵖ(w dμ)`, which follow by integrating over the threshold.

The proof decomposes `A`, on each finite set of times, by the first time the threshold is
exceeded, and exhausts the past by finite sets of times.

## Main declarations

* `TauCeti.mul_setLIntegral_lt_iSup_le_setLIntegral_mul`: the level-set inequality for a weight
  dominated by `v` on each conditioning level.
* `TauCeti.mul_setLIntegral_lt_iSup_le_setLIntegral_mul_condLExp`: the same with the conditional
  expectations of the weight, on a σ-finite filtration.
* `TauCeti.mul_measure_lt_iSup_le_setLIntegral`: the unweighted inequality.
* `TauCeti.mul_setLIntegral_lt_iSup_enorm_le_setLIntegral_mul_condLExp`: the weighted inequality
  for the norms of a Banach-valued process whose earlier values are relative conditional
  expectations of its value at `n`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 3.2, pp. 174–177.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  {ℱ : Filtration ι m0} {u v : ι → Ω → ℝ≥0∞} {w : Ω → ℝ≥0∞} {n : ι}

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

/-- **Weighted level-set inequality for Doob's maximal function.** Let `u` be a nonnegative
process, measurable for `ℱ j` at each time `j ≤ n`, whose integral over every `ℱ j`-measurable
set is at most that of `u n`. If the `ℱ j`-measurable function `v j` dominates the weight `w` in
the same sense, then the `w`-measure of the set where the running supremum of `u` up to `n`
exceeds `t` is controlled by `u n` against the supremum of the `v j`. -/
theorem mul_setLIntegral_lt_iSup_le_setLIntegral_mul [Countable ι]
    (hu : ∀ j ≤ n, Measurable[ℱ j] (u j))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    (t : ℝ≥0∞) :
    t * ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, w ω ∂μ ≤
      ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, u n ω * ⨆ j ≤ n, v j ω ∂μ := by
  -- Exhaust the crossing set by its traces on the finite sets of times `≤ n`.
  set A : Finset ι → Set Ω := fun S ↦ ⋃ j ∈ S.filter (· ≤ n), {ω | t < u j ω}
  have hA : {ω | t < ⨆ j ≤ n, u j ω} = ⋃ S, A S := by
    ext ω
    simp only [mem_ofPred_eq, lt_iSup_iff, mem_iUnion, A, Finset.mem_filter, exists_prop]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨{j}, j, ⟨Finset.mem_singleton_self j, hj⟩, h⟩,
      fun ⟨_, j, ⟨_, hj⟩, h⟩ ↦ ⟨j, hj, h⟩⟩
  have hdir : Directed (· ⊆ ·) A := fun S T ↦ ⟨S ∪ T,
    biUnion_subset_biUnion_left fun j hj ↦ by
      simp only [Finset.coe_filter, mem_ofPred_eq, Finset.mem_union] at hj ⊢; tauto,
    biUnion_subset_biUnion_left fun j hj ↦ by
      simp only [Finset.coe_filter, mem_ofPred_eq, Finset.mem_union] at hj ⊢; tauto⟩
  rw [hA, setLIntegral_iUnion_of_directed _ hdir, ENNReal.mul_iSup]
  refine iSup_le fun S ↦ ?_
  have h := mul_setLIntegral_inter_biUnion_le hu hsub hv hw t (S.filter (· ≤ n))
    (fun j hj ↦ (Finset.mem_filter.1 hj).2) univ fun _ _ ↦ MeasurableSet.univ
  rw [univ_inter] at h
  exact h.trans (lintegral_mono_set (subset_iUnion A S))

/-- **Weighted level-set inequality with conditional weights.** On a σ-finite filtration the
weight `w` may be lifted to the supremum of its conditional expectations `μ⁻[w | ℱ j]` over the
times `j ≤ n`. -/
theorem mul_setLIntegral_lt_iSup_le_setLIntegral_mul_condLExp [Countable ι]
    [SigmaFiniteFiltration μ ℱ] (hu : ∀ j ≤ n, Measurable[ℱ j] (u j))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (w : Ω → ℝ≥0∞) (t : ℝ≥0∞) :
    t * ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, w ω ∂μ ≤
      ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, u n ω * ⨆ j ≤ n, μ⁻[w | ℱ j] ω ∂μ :=
  mul_setLIntegral_lt_iSup_le_setLIntegral_mul hu hsub (fun _ _ ↦ measurable_condLExp _ _ _)
    (fun j _ _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge) t

/-- **Doob's first-crossing inequality.** For a nonnegative process dominated by its value at
`n` in the sense of set integrals on each conditioning level, `t` times the measure of the set
where its running supremum up to `n` exceeds `t` is at most the integral of `u n` over that
set. -/
theorem mul_measure_lt_iSup_le_setLIntegral [Countable ι]
    (hu : ∀ j ≤ n, Measurable[ℱ j] (u j))
    (hsub : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, u j ω ∂μ ≤ ∫⁻ ω in s, u n ω ∂μ)
    (t : ℝ≥0∞) :
    t * μ {ω | t < ⨆ j ≤ n, u j ω} ≤ ∫⁻ ω in {ω | t < ⨆ j ≤ n, u j ω}, u n ω ∂μ := by
  have h := mul_setLIntegral_lt_iSup_le_setLIntegral_mul (w := 1) (v := fun _ _ ↦ 1) hu hsub
    (fun _ _ ↦ measurable_const) (fun _ _ _ _ ↦ le_rfl) t
  have hone : ⨆ j, ⨆ (_ : j ≤ n), (1 : ℝ≥0∞) = 1 :=
    le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) (le_iSup₂_of_le n le_rfl le_rfl)
  simpa only [Pi.one_apply, setLIntegral_one, hone, mul_one] using h

/-- **Weighted level-set inequality for Banach-valued martingales.** Let `f` be a process with
values in a Banach space, strongly measurable for `ℱ j` at each time `j ≤ n`, such that `f n`
is σ-integrable over each `ℱ j` and `f j` is its relative conditional expectation on `ℱ j`.
Then the norms of `f` satisfy the weighted level-set inequality, with the weight lifted to the
supremum of its conditional expectations. `f n` need not be integrable; σ-integrability over
each `ℱ j` suffices. -/
theorem mul_setLIntegral_lt_iSup_enorm_le_setLIntegral_mul_condLExp [Countable ι]
    [SigmaFiniteFiltration μ ℱ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ι → Ω → E} (hf : ∀ j ≤ n, StronglyMeasurable[ℱ j] (f j))
    (hint : ∀ j ≤ n, SigmaIntegrable (ℱ j) (f n) μ)
    (hcond : ∀ j ≤ n, IsRelativeCondExp (ℱ.le j) μ (f n) (f j)) (w : Ω → ℝ≥0∞) (t : ℝ≥0∞) :
    t * ∫⁻ ω in {ω | t < ⨆ j ≤ n, ‖f j ω‖ₑ}, w ω ∂μ ≤
      ∫⁻ ω in {ω | t < ⨆ j ≤ n, ‖f j ω‖ₑ}, ‖f n ω‖ₑ * ⨆ j ≤ n, μ⁻[w | ℱ j] ω ∂μ :=
  mul_setLIntegral_lt_iSup_le_setLIntegral_mul_condLExp (u := fun j ω ↦ ‖f j ω‖ₑ)
    (fun j hj ↦ (hf j hj).eNorm)
    (fun j hj _ hs ↦ (hcond j hj).setLIntegral_eNorm_le hs ((hint j hj).restrict _)) w t

end TauCeti
