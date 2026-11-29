/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.Notation
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Dvoretzky's inequality

Let `𝒢` be a filtration, `A 0, …, A (N - 1)` null measurable events and `δ ≥ 0` an almost
everywhere `𝒢 0`-measurable function. Dvoretzky's inequality bounds the conditional probability
of the union of the events given `𝒢 0` by `δ` plus the conditional probability that the sum of
the conditional probabilities `μ⟦A m | 𝒢 m⟧` exceeds `δ`:

```text
μ⟦⋃ m < N, A m | 𝒢 0⟧ ≤ δ + μ⟦{δ < ∑ m < N, μ⟦A m | 𝒢 m⟧} | 𝒢 0⟧   almost everywhere.
```

Taking expectations with a constant `δ` gives the unconditional form
`μ (⋃ m < N, A m) ≤ δ + μ {δ < ∑ m < N, μ⟦A m | 𝒢 m⟧}`. The inequality is usually stated for
events with `A m` in `𝒢 (m + 1)`, so that `μ⟦A m | 𝒢 m⟧` is the one-step conditional probability
of `A m`, but it holds for arbitrary null measurable events. In the central limit theorem for
martingale difference arrays it is applied to the events `{ε < |X n j|}` of one row, to show that
the conditional Lindeberg condition forces the row maxima to tend to `0` in probability.

## Main results

* `TauCeti.MeasureTheory.condExp_biUnion_le_add_condExp_lt_sum`: Dvoretzky's inequality, in its
  conditional form.
* `TauCeti.MeasureTheory.measure_biUnion_le_add_measure_lt_sum`: its unconditional form, for a
  probability measure and a constant `δ`.

## Implementation notes

The proof is Durrett's induction on the number of events. Peeling off `A 0`, the induction
hypothesis is applied to the filtration `𝒢 1 ≤ 𝒢 2 ≤ ⋯`, the events `A 1, …, A N` and the
threshold `δ - μ⟦A 0 | 𝒢 0⟧`, clipped below at `0` so that it stays nonnegative;
where `δ < μ⟦A 0 | 𝒢 0⟧` the inequality holds trivially. The induction runs for measurable events
and a strongly measurable `δ`; null measurable events and an almost everywhere measurable `δ` are
then replaced by measurable representatives, which changes both sides only on a null set.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Lemma 8.2.7 (p. 400).
* A. Dvoretzky, *Asymptotic normality for sums of dependent random variables*, Proc. Sixth
  Berkeley Symp. Math. Statist. Probab. 2 (1972), 513–535.
-/

public section

open MeasureTheory Finset
open scoped ProbabilityTheory NNReal

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The event that a sum of conditional probabilities exceeds a measurable threshold is
measurable. -/
private lemma measurableSet_lt_sum_condExp {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ m, 𝒢 m ≤ m₀)
    {δ : Ω → ℝ} (hδ : Measurable δ) (A : ℕ → Set Ω) (N : ℕ) :
    MeasurableSet {ω | δ ω < ∑ m ∈ range N, (μ⟦A m | 𝒢 m⟧) ω} :=
  measurableSet_lt hδ <| Finset.measurable_fun_sum _ fun m _ ↦
    (stronglyMeasurable_condExp.measurable.mono (h𝒢 m) le_rfl)

/-- Where `δ` is below the conditional probability `μ⟦A 0 | 𝒢 0⟧` of the first event, the sum of
the conditional probabilities of `A 0, …, A N` exceeds `δ` almost surely, so its conditional
probability given `𝒢 0` is `1`. -/
private lemma one_le_condExp_lt_sum_succ [IsFiniteMeasure μ] (𝒢 : Filtration ℕ m₀) (N : ℕ)
    (A : ℕ → Set Ω) {δ : Ω → ℝ} (hδ : StronglyMeasurable[𝒢 0] δ) :
    ∀ᵐ ω ∂μ, δ ω < (μ⟦A 0 | 𝒢 0⟧) ω →
      1 ≤ (μ⟦{ω | δ ω < ∑ m ∈ range (N + 1), (μ⟦A m | 𝒢 m⟧) ω} | 𝒢 0⟧) ω := by
  set B := {ω | δ ω < (μ⟦A 0 | 𝒢 0⟧) ω}
  set E := {ω | δ ω < ∑ m ∈ range (N + 1), (μ⟦A m | 𝒢 m⟧) ω}
  have hB : MeasurableSet[𝒢 0] B :=
    measurableSet_lt hδ.measurable stronglyMeasurable_condExp.measurable
  have hE : MeasurableSet E :=
    measurableSet_lt_sum_condExp 𝒢.le (hδ.measurable.mono (𝒢.le 0) le_rfl) A (N + 1)
  have hsub : B.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ] E.indicator fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_all_iff.2 fun m ↦
      condExp_indicator_one_nonneg (μ := μ) (m := 𝒢 (m + 1)) (A (m + 1))] with ω hω
    by_cases hωB : ω ∈ B
    · have hωE : ω ∈ E := by
        simp only [B, E, Set.mem_ofPred_eq, sum_range_succ'] at hωB ⊢
        linarith [sum_nonneg fun m (_ : m ∈ range N) ↦ hω m]
      simp [Set.indicator_of_mem hωB, Set.indicator_of_mem hωE]
    · rw [Set.indicator_of_notMem hωB]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hBi : Integrable (B.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const 1).indicator (𝒢.le 0 _ hB)
  have hBc : μ⟦B | 𝒢 0⟧ = B.indicator fun _ ↦ (1 : ℝ) :=
    condExp_of_stronglyMeasurable (𝒢.le 0) (stronglyMeasurable_const.indicator hB) hBi
  filter_upwards [condExp_mono (m := 𝒢 0) hBi ((integrable_const 1).indicator hE) hsub]
    with ω hω hωB
  rw [hBc, Set.indicator_of_mem hωB] at hω
  exact hω

/-- On a `𝒢 0`-measurable event `D` on which a threshold `δ'` for the events `A 1, …, A N` is what
is left of `δ` after the conditional probability of `A 0`, the conditional probability that the sum
of the conditional probabilities of `A 1, …, A N` exceeds `δ'` is at most the conditional
probability that the sum for `A 0, …, A N` exceeds `δ`. -/
private lemma indicator_condExp_lt_sum_le [IsFiniteMeasure μ] (𝒢 : Filtration ℕ m₀) (N : ℕ)
    (A : ℕ → Set Ω) {δ δ' : Ω → ℝ} (hδ : Measurable δ) (hδ' : Measurable δ') {D : Set Ω}
    (hD : MeasurableSet[𝒢 0] D) (hδ'D : ∀ ω ∈ D, δ' ω = δ ω - (μ⟦A 0 | 𝒢 0⟧) ω) :
    D.indicator (μ⟦{ω | δ' ω < ∑ m ∈ range N, (μ⟦A (m + 1) | 𝒢 (m + 1)⟧) ω} | 𝒢 0⟧) ≤ᵐ[μ]
      μ⟦{ω | δ ω < ∑ m ∈ range (N + 1), (μ⟦A m | 𝒢 m⟧) ω} | 𝒢 0⟧ := by
  set E' := {ω | δ' ω < ∑ m ∈ range N, (μ⟦A (m + 1) | 𝒢 (m + 1)⟧) ω}
  set E := {ω | δ ω < ∑ m ∈ range (N + 1), (μ⟦A m | 𝒢 m⟧) ω}
  have hE' : MeasurableSet E' :=
    measurableSet_lt_sum_condExp (μ := μ) (𝒢 := fun m ↦ 𝒢 (m + 1)) (fun m ↦ 𝒢.le _) hδ'
      (fun m ↦ A (m + 1)) N
  have hE : MeasurableSet E := measurableSet_lt_sum_condExp 𝒢.le hδ A (N + 1)
  refine (condExp_indicator ((integrable_const 1).indicator hE') hD).symm.trans_le
    (condExp_mono (((integrable_const 1).indicator hE').indicator (𝒢.le 0 _ hD))
      ((integrable_const 1).indicator hE) (ae_of_all _ ?_))
  rw [Set.indicator_indicator]
  refine Set.indicator_le_indicator_of_subset (fun ω ⟨hωD, hωE'⟩ ↦ ?_) (fun _ ↦ zero_le_one)
  simp only [E', E, Set.mem_ofPred_eq, sum_range_succ', hδ'D ω hωD] at hωE' ⊢
  linarith

/-- The induction step of Dvoretzky's inequality: a bound for the events `A 1, …, A N` with a
threshold `δ'` that is what is left of `δ` after the conditional probability of `A 0`, wherever
`δ` is at least that conditional probability, gives the bound for the events `A 0, …, A N` with
the threshold `δ`. -/
private lemma condExp_biUnion_lt_succ_le [IsFiniteMeasure μ] (𝒢 : Filtration ℕ m₀) (N : ℕ)
    {A : ℕ → Set Ω} (hA : ∀ m < N + 1, MeasurableSet (A m)) {δ δ' : Ω → ℝ}
    (hδ : StronglyMeasurable[𝒢 0] δ) (hδ₀ : 0 ≤ᵐ[μ] δ) (hδ' : Measurable δ')
    (hδ'δ : ∀ ω, (μ⟦A 0 | 𝒢 0⟧) ω ≤ δ ω → δ' ω = δ ω - (μ⟦A 0 | 𝒢 0⟧) ω)
    (hrest : μ⟦⋃ m < N, A (m + 1) | 𝒢 0⟧ ≤ᵐ[μ]
      δ' + μ⟦{ω | δ' ω < ∑ m ∈ range N, (μ⟦A (m + 1) | 𝒢 (m + 1)⟧) ω} | 𝒢 0⟧) :
    μ⟦⋃ m < N + 1, A m | 𝒢 0⟧ ≤ᵐ[μ]
      δ + μ⟦{ω | δ ω < ∑ m ∈ range (N + 1), (μ⟦A m | 𝒢 m⟧) ω} | 𝒢 0⟧ := by
  set q := μ⟦A 0 | 𝒢 0⟧
  have hqm : StronglyMeasurable[𝒢 0] q := stronglyMeasurable_condExp
  set D := {ω | q ω ≤ δ ω}
  have hD : MeasurableSet[𝒢 0] D := measurableSet_le hqm.measurable hδ.measurable
  -- Compare pointwise, according to the position of `δ` relative to `q`: below `q`, the right
  -- side is at least `1`; above `q`, the bound comes from `hrest`.
  filter_upwards [hrest,
    condExp_indicator_one_union_le (m := 𝒢 0) (hA 0 N.succ_pos).nullMeasurableSet
      (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun (hm : m < N) ↦
        hA (m + 1) (by omega)).nullMeasurableSet,
    indicator_condExp_lt_sum_le (μ := μ) 𝒢 N A (hδ.measurable.mono (𝒢.le 0) le_rfl) hδ' hD
      fun ω hω ↦ hδ'δ ω hω,
    one_le_condExp_lt_sum_succ (μ := μ) 𝒢 N A hδ, hδ₀,
    condExp_indicator_one_le_one (μ := μ) (m := 𝒢 0) (⋃ m < N + 1, A m),
    condExp_indicator_one_nonneg (μ := μ) (m := 𝒢 0) (A 0),
    condExp_indicator_one_nonneg (μ := μ) (m := 𝒢 0)
      {ω | δ ω < ∑ m ∈ range (N + 1), (μ⟦A m | 𝒢 m⟧) ω}] with ω h₁ h₂ h₃ h₄ h₅ hU hq hE
  rw [Set.biUnion_lt_succ'] at hU ⊢
  simp only [Pi.add_apply, Pi.zero_apply, Pi.one_apply] at h₁ h₂ h₅ hU hq hE ⊢
  by_cases hωB : δ ω < q ω
  · linarith [h₄ hωB]
  have hωD : ω ∈ D := not_lt.1 hωB
  rw [Set.indicator_of_mem hωD] at h₃
  rw [hδ'δ ω hωD] at h₁
  linarith

/-- Dvoretzky's inequality for measurable events and a strongly measurable threshold, proved by
induction on the number of events. -/
private lemma condExp_biUnion_le_add_condExp_lt_sum_of_measurable [IsFiniteMeasure μ]
    (𝒢 : Filtration ℕ m₀)
    {N : ℕ} {A : ℕ → Set Ω} (hA : ∀ m < N, MeasurableSet (A m)) {δ : Ω → ℝ}
    (hδ : StronglyMeasurable[𝒢 0] δ) (hδ₀ : 0 ≤ᵐ[μ] δ) :
    μ⟦⋃ m < N, A m | 𝒢 0⟧ ≤ᵐ[μ]
      δ + μ⟦{ω | δ ω < ∑ m ∈ range N, (μ⟦A m | 𝒢 m⟧) ω} | 𝒢 0⟧ := by
  -- Induction on `N`, for all filtrations, events and thresholds at once (Durrett's proof).
  induction N generalizing 𝒢 A δ with
  | zero =>
    filter_upwards [hδ₀, condExp_indicator_one_nonneg (μ := μ) (m := 𝒢 0)
      {ω | δ ω < ∑ m ∈ range 0, (μ⟦A m | 𝒢 m⟧) ω}] with ω h₁ h₂
    have hU : (⋃ m < 0, A m) = ∅ := by simp
    rw [hU, Set.indicator_empty', condExp_zero]
    simp only [Pi.zero_apply, Pi.add_apply] at h₁ h₂ ⊢
    linarith
  | succ N ih =>
    set q := μ⟦A 0 | 𝒢 0⟧
    have hqm : StronglyMeasurable[𝒢 0] q := stronglyMeasurable_condExp
    -- The threshold for the remaining events `A 1, …, A N`: what is left of `δ` once the
    -- conditional probability of `A 0` is spent, clipped below at `0` to keep it nonnegative.
    set δ' : Ω → ℝ := fun ω ↦ max (δ ω - q ω) 0
    have hδ'm : StronglyMeasurable[𝒢 0] δ' :=
      ((hδ.measurable.sub hqm.measurable).max measurable_const).stronglyMeasurable
    refine condExp_biUnion_lt_succ_le 𝒢 N hA hδ hδ₀ (hδ'm.measurable.mono (𝒢.le 0) le_rfl)
      (fun ω h₁ ↦ max_eq_left (sub_nonneg.2 h₁)) ?_
    -- The induction hypothesis, for the filtration `𝒢 1 ≤ 𝒢 2 ≤ ⋯`, the events `A 1, …, A N` and
    -- the threshold `δ'`, conditioned further down to `𝒢 0`.
    exact condExp_le_add_condExp_of_le (𝒢.mono zero_le_one) (𝒢.le 1) hδ'm.aestronglyMeasurable <|
      ih ⟨fun i ↦ 𝒢 (i + 1), fun _ _ hij ↦ 𝒢.mono (by omega), fun i ↦ 𝒢.le (i + 1)⟩
        (fun m hm ↦ hA _ (by omega)) (hδ'm.mono (𝒢.mono zero_le_one))
        (ae_of_all _ fun ω ↦ le_max_right _ _)

/-- **Dvoretzky's inequality.** Let `A m`, `m < N`, be null measurable events, `𝒢` a filtration and
`δ` an almost everywhere nonnegative, almost everywhere `𝒢 0`-measurable function. Then the
conditional probability given `𝒢 0` of the union of the `A m` is at most `δ` plus the
conditional probability given `𝒢 0` that the sum of the conditional probabilities
`μ⟦A m | 𝒢 m⟧` exceeds `δ`. -/
theorem condExp_biUnion_le_add_condExp_lt_sum [IsFiniteMeasure μ] (𝒢 : Filtration ℕ m₀)
    {N : ℕ} {A : ℕ → Set Ω} (hA : ∀ m < N, NullMeasurableSet (A m) μ) {δ : Ω → ℝ}
    (hδ : AEStronglyMeasurable[𝒢 0] δ μ) (hδ₀ : 0 ≤ᵐ[μ] δ) :
    μ⟦⋃ m < N, A m | 𝒢 0⟧ ≤ᵐ[μ]
      δ + μ⟦{ω | δ ω < ∑ m ∈ range N, (μ⟦A m | 𝒢 m⟧) ω} | 𝒢 0⟧ := by
  -- Replace the `A m` and `δ` by measurable representatives, which changes both sides only on a
  -- null set.
  set A' : ℕ → Set Ω := fun m ↦ toMeasurable μ (A m)
  have hA' (m : ℕ) (hm : m < N) : A' m =ᵐ[μ] A m := (hA m hm).toMeasurable_ae_eq
  have hU : (⋃ m < N, A' m) =ᵐ[μ] ⋃ m < N, A m :=
    ae_eq_set_biUnion (s := Set.Iio N) (Set.finite_Iio N).countable hA'
  have hsum : ∀ᵐ ω ∂μ, ∑ m ∈ range N, (μ⟦A' m | 𝒢 m⟧) ω = ∑ m ∈ range N, (μ⟦A m | 𝒢 m⟧) ω := by
    have h (m : ℕ) : ∀ᵐ ω ∂μ, m < N → (μ⟦A' m | 𝒢 m⟧) ω = (μ⟦A m | 𝒢 m⟧) ω := by
      by_cases hm : m < N
      · filter_upwards [condExp_congr_ae (m := 𝒢 m) (indicator_ae_eq_of_ae_eq_set (hA' m hm)
          (f := fun _ ↦ (1 : ℝ)))] with ω hω _ using hω
      · exact ae_of_all _ fun _ h ↦ absurd h hm
    filter_upwards [ae_all_iff.2 h] with ω hω
    exact sum_congr rfl fun m hm ↦ hω m (mem_range.1 hm)
  have hE : {ω | hδ.mk δ ω < ∑ m ∈ range N, (μ⟦A' m | 𝒢 m⟧) ω} =ᵐ[μ]
      {ω | δ ω < ∑ m ∈ range N, (μ⟦A m | 𝒢 m⟧) ω} := by
    filter_upwards [hsum, hδ.ae_eq_mk] with ω h₁ h₂
    simp only [h₁, h₂]
  filter_upwards [condExp_biUnion_le_add_condExp_lt_sum_of_measurable 𝒢
      (fun m _ ↦ measurableSet_toMeasurable μ (A m)) hδ.stronglyMeasurable_mk
      (hδ₀.trans_eq hδ.ae_eq_mk),
    condExp_congr_ae (m := 𝒢 0) (indicator_ae_eq_of_ae_eq_set hU (f := fun _ ↦ (1 : ℝ))),
    condExp_congr_ae (m := 𝒢 0) (indicator_ae_eq_of_ae_eq_set hE (f := fun _ ↦ (1 : ℝ))),
    hδ.ae_eq_mk] with ω h₁ h₂ h₃ h₄
  simp only [Pi.add_apply] at h₁ ⊢
  rwa [← h₂, ← h₃, h₄]

/-- **Dvoretzky's inequality**, unconditional form. Let `A m`, `m < N`, be null measurable events,
`𝒢` a filtration and `δ ≥ 0` a constant. Then the probability of the union of the
`A m` is at most `δ` plus the probability that the sum of the conditional probabilities
`μ⟦A m | 𝒢 m⟧` exceeds `δ`. -/
theorem measure_biUnion_le_add_measure_lt_sum [IsProbabilityMeasure μ] (𝒢 : Filtration ℕ m₀)
    {N : ℕ} {A : ℕ → Set Ω} (hA : ∀ m < N, NullMeasurableSet (A m) μ) (δ : ℝ≥0) :
    μ (⋃ m < N, A m) ≤ δ + μ {ω | (δ : ℝ) < ∑ m ∈ range N, (μ⟦A m | 𝒢 m⟧) ω} := by
  have hU : NullMeasurableSet (⋃ m < N, A m) μ :=
    NullMeasurableSet.biUnion (Set.finite_Iio N).countable hA
  have hE := measurableSet_lt_sum_condExp (μ := μ) 𝒢.le (measurable_const (a := (δ : ℝ))) A N
  have h := integral_mono_ae integrable_condExp ((integrable_const _).add integrable_condExp)
    (condExp_biUnion_le_add_condExp_lt_sum (μ := μ) 𝒢 hA (δ := fun _ ↦ (δ : ℝ))
      aestronglyMeasurable_const (ae_of_all _ fun _ ↦ δ.coe_nonneg))
  simp only [Pi.add_apply] at h
  rw [integral_condExp (𝒢.le 0), integral_add (integrable_const _) integrable_condExp,
    integral_condExp (𝒢.le 0), integral_indicator₀ hU, setIntegral_const, integral_const,
    integral_indicator_const _ hE, probReal_univ] at h
  simp only [smul_eq_mul, mul_one, one_mul] at h
  rw [← ofReal_measureReal (measure_ne_top μ _), ← ofReal_measureReal (measure_ne_top μ _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add δ.coe_nonneg measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal h

end MeasureTheory

end TauCeti
