/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Dvoretzky's inequality and the maxima of arrays

Let `𝒢 0 ≤ 𝒢 1 ≤ ⋯` be a filtration, `A 0, …, A (N - 1)` events, and `p j = P(A j | 𝒢 j)` the
conditional probability of the `j`-th event given the `j`-th σ-algebra. Dvoretzky's inequality
bounds the conditional probability of the union of the events through the sum of the conditional
probabilities: for every nonnegative `𝒢 0`-measurable `δ`,
`P(A 0 ∪ ⋯ ∪ A (N - 1) | 𝒢 0) ≤ δ + P(∑_{j < N} p j > δ | 𝒢 0)` almost everywhere.
Taking expectations with a constant `δ` gives
`P(A 0 ∪ ⋯ ∪ A (N - 1)) ≤ δ + P(∑_{j < N} p j > δ)`. In the usual application `A j` lies in
`𝒢 (j + 1)`, but the inequality needs no adaptedness of the events.

The proof stops the sum at the predictable time when it first exceeds `δ`: the event
`B j = {∑_{i ≤ j} p i ≤ δ}` lies in `𝒢 j`, so `P(A j ∩ B j | 𝒢 0) = E[p j 1_{B j} | 𝒢 0]`, the
union is covered by the events `A j ∩ B j` together with `{∑_{j < N} p j > δ}`, and
`∑_j p j 1_{B j} ≤ δ`.

The application is to an array of square-integrable random variables `X n j`, `j < k n`, with row
filtrations `ℱ n`, as in the central limit theorems for martingale difference arrays. With
`A j = {|X n j| > ε}` and the conditional Chebyshev inequality
`P(|X n j| > ε | ℱ n j) ≤ ε⁻² E[(X n j)² 1{|X n j| > ε} | ℱ n j]`, Dvoretzky's inequality shows
that the conditional Lindeberg condition forces the row maxima `maxⱼ |X n j|` to tend to `0` in
probability.

## Main results

* `TauCeti.MeasureTheory.condExp_indicator_biUnion_le`: Dvoretzky's inequality for conditional
  probabilities given `𝒢 0`.
* `TauCeti.MeasureTheory.measureReal_biUnion_le_add`: its unconditional form for a constant `δ`.
* `TauCeti.MeasureTheory.condExp_indicator_lt_abs_le`: the conditional Chebyshev inequality
  `P(|Y| > ε | m) ≤ ε⁻² E[Y² 1{|Y| > ε} | m]`.
* `TauCeti.MeasureTheory.tendstoInMeasure_sup_nnnorm_of_condExp_lindeberg`: if the conditional
  Lindeberg sums tend to `0` in probability for every `ε > 0`, so do the row maxima.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Lemma 8.2.7 (after Dvoretzky)
  and the proof of (8.2.3), §8.2.
* A. Dvoretzky, *Asymptotic normality for sums of dependent random variables*, Proc. Sixth
  Berkeley Symp. Math. Statist. Probab. 2 (1972), 513–535.
-/

public section

open MeasureTheory Finset Filter

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m₀}
  {A : ℕ → Set Ω} {N : ℕ}

/-- If every partial sum `∑_{i ≤ j} p i` of nonnegative reals is compared with `δ ≥ 0`, the terms
`p j` whose partial sum up to `j` is at most `δ` add up to at most `δ`. -/
private lemma sum_range_ite_sum_le_le {p : ℕ → ℝ} {δ : ℝ} (hp : ∀ j, 0 ≤ p j) (hδ : 0 ≤ δ)
    (N : ℕ) : ∑ j ∈ range N, (if ∑ i ∈ range (j + 1), p i ≤ δ then p j else 0) ≤ δ := by
  induction N with
  | zero => simpa using hδ
  | succ N ih =>
    rw [sum_range_succ]
    split_ifs with h
    · calc _ ≤ ∑ j ∈ range N, p j + p N := by
            gcongr with j
            split_ifs <;> linarith [hp j]
        _ ≤ δ := by rwa [← sum_range_succ]
    · simpa using ih

/-- The union of the events `A j`, `j < N`, is covered by the events `A j ∩ {∑_{i ≤ j} p i ≤ δ}`
together with `{δ < ∑_{j < N} p j}`, as soon as the `p j` are nonnegative at the point. -/
private lemma indicator_biUnion_le_sum_add (A : ℕ → Set Ω) (p : ℕ → Ω → ℝ) (δ : Ω → ℝ)
    (N : ℕ) {ω : Ω} (hp : ∀ j, 0 ≤ p j ω) :
    (⋃ j ∈ range N, A j).indicator 1 ω ≤
      ∑ j ∈ range N, {ω | ∑ i ∈ range (j + 1), p i ω ≤ δ ω}.indicator ((A j).indicator 1) ω +
        {ω | δ ω < ∑ j ∈ range N, p j ω}.indicator (1 : Ω → ℝ) ω := by
  have hind : ∀ j, 0 ≤ {ω | ∑ i ∈ range (j + 1), p i ω ≤ δ ω}.indicator
      ((A j).indicator (1 : Ω → ℝ)) ω := fun j ↦
    Set.indicator_nonneg (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) ω
  have hC : 0 ≤ {ω | δ ω < ∑ j ∈ range N, p j ω}.indicator (1 : Ω → ℝ) ω :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  by_cases hU : ω ∈ ⋃ j ∈ range N, A j
  swap
  · rw [Set.indicator_of_notMem hU]
    exact add_nonneg (sum_nonneg fun j _ ↦ hind j) hC
  obtain ⟨j, hj, hωA⟩ := Set.mem_iUnion₂.1 hU
  rw [Set.indicator_of_mem hU, Pi.one_apply]
  by_cases hωC : δ ω < ∑ j ∈ range N, p j ω
  · rw [Set.indicator_of_mem (s := {ω | δ ω < ∑ j ∈ range N, p j ω}) hωC, Pi.one_apply,
      le_add_iff_nonneg_left]
    exact sum_nonneg fun j _ ↦ hind j
  · have hωB : ∑ i ∈ range (j + 1), p i ω ≤ δ ω :=
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (mem_range.1 hj))
        fun i _ _ ↦ hp i).trans (not_lt.1 hωC)
    calc (1 : ℝ) = {ω | ∑ i ∈ range (j + 1), p i ω ≤ δ ω}.indicator ((A j).indicator 1) ω := by
          rw [Set.indicator_of_mem (s := {ω | ∑ i ∈ range (j + 1), p i ω ≤ δ ω}) hωB,
            Set.indicator_of_mem hωA, Pi.one_apply]
      _ ≤ _ := single_le_sum (f := fun j ↦ {ω | ∑ i ∈ range (j + 1), p i ω ≤ δ ω}.indicator
            ((A j).indicator 1) ω) (fun j _ ↦ hind j) hj
      _ ≤ _ := le_add_of_nonneg_right hC

/-- For a sequence `p` adapted to `𝒢` and an `𝒢 0`-measurable `δ`, the event
`{∑_{i ≤ j} p i ≤ δ}` lies in `𝒢 j`: stopping when the partial sums first exceed `δ` is
predictable. -/
private lemma measurableSet_sum_range_le {p : ℕ → Ω → ℝ} (hp : ∀ j, StronglyMeasurable[𝒢 j] (p j))
    {δ : Ω → ℝ} (hδm : StronglyMeasurable[𝒢 0] δ) (j : ℕ) :
    MeasurableSet[𝒢 j] {ω | ∑ i ∈ range (j + 1), p i ω ≤ δ ω} :=
  measurableSet_le (Finset.measurable_fun_sum _ fun i hi ↦ (hp i).measurable.mono
      (𝒢.mono (Nat.lt_succ_iff.1 (mem_range.1 hi))) le_rfl)
    (hδm.measurable.mono (𝒢.mono (Nat.zero_le j)) le_rfl)

/-- For an integrable sequence `p` adapted to `𝒢` with values in `[0, 1]` and a nonnegative
`𝒢 0`-measurable `δ`, the conditional expectation given `𝒢 0` of the sum stopped before the partial
sums exceed `δ`, `∑_{j < N} p j 1{∑_{i ≤ j} p i ≤ δ}`, is at most `δ`. -/
private lemma condExp_sum_indicator_sum_range_le [IsFiniteMeasure μ] {p : ℕ → Ω → ℝ}
    (hp : ∀ j, StronglyMeasurable[𝒢 j] (p j)) (hpint : ∀ j, Integrable (p j) μ)
    (hp₀ : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ p j ω) (hp₁ : ∀ᵐ ω ∂μ, ∀ j < N, p j ω ≤ 1)
    {δ : Ω → ℝ} (hδm : StronglyMeasurable[𝒢 0] δ) (hδ : 0 ≤ᵐ[μ] δ) :
    μ[∑ j ∈ range N, {ω | ∑ i ∈ range (j + 1), p i ω ≤ δ ω}.indicator (p j) | 𝒢 0] ≤ᵐ[μ] δ := by
  -- The stopped sum is at most `min δ N`, a bounded `𝒢 0`-measurable function.
  set g : Ω → ℝ := fun ω ↦ min (δ ω) N
  have hg_meas : StronglyMeasurable[𝒢 0] g :=
    (continuous_id.min continuous_const).comp_stronglyMeasurable hδm
  have hg_int : Integrable g μ := by
    refine Integrable.of_bound (hg_meas.mono (𝒢.le 0)).aestronglyMeasurable N ?_
    filter_upwards [hδ] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hω (Nat.cast_nonneg N))]
    exact min_le_right _ _
  have hstopped : ∑ j ∈ range N, {ω | ∑ i ∈ range (j + 1), p i ω ≤ δ ω}.indicator (p j)
      ≤ᵐ[μ] g := by
    filter_upwards [hp₀, hp₁, hδ] with ω hω₀ hω₁ hωδ
    simp only [Finset.sum_apply, g]
    refine le_min ?_ ?_
    · convert sum_range_ite_sum_le_le hω₀ hωδ N using 2 with j
      simp [Set.indicator_apply]
    · calc _ ≤ ∑ _j ∈ range N, (1 : ℝ) := sum_le_sum fun j hj ↦ by
            rw [Set.indicator_apply]
            split_ifs
            · exact hω₁ j (mem_range.1 hj)
            · exact zero_le_one
        _ = N := by simp
  filter_upwards [condExp_mono (m := 𝒢 0) (integrable_finsetSum' _ fun j _ ↦
    (hpint j).indicator (𝒢.le j _ (measurableSet_sum_range_le hp hδm j))) hg_int hstopped]
    with ω hω
  rw [condExp_of_stronglyMeasurable (𝒢.le 0) hg_meas hg_int] at hω
  exact hω.trans (min_le_left _ _)

/-- **Dvoretzky's inequality.** Let `𝒢` be a filtration, `A 0, …, A (N - 1)` null-measurable
events and `δ` a nonnegative `𝒢 0`-measurable function. Then, almost everywhere,
`P(A 0 ∪ ⋯ ∪ A (N - 1) | 𝒢 0) ≤ δ + P(∑_{j < N} P(A j | 𝒢 j) > δ | 𝒢 0)`, where a conditional
probability `P(A | 𝒢 j)` is the conditional expectation `μ[A.indicator 1 | 𝒢 j]`. -/
theorem condExp_indicator_biUnion_le [IsFiniteMeasure μ]
    (hA : ∀ j < N, NullMeasurableSet (A j) μ)
    {δ : Ω → ℝ} (hδm : StronglyMeasurable[𝒢 0] δ) (hδ : 0 ≤ᵐ[μ] δ) :
    μ[(⋃ j ∈ range N, A j).indicator 1 | 𝒢 0] ≤ᵐ[μ]
      δ + μ[{ω | δ ω < ∑ j ∈ range N, μ[(A j).indicator 1 | 𝒢 j] ω}.indicator 1 | 𝒢 0] := by
  -- The conditional probabilities `p j`, and the events `B j ∈ 𝒢 j` on which the partial sums of
  -- the `p i` up to `j` are still at most `δ`.
  set p : ℕ → Ω → ℝ := fun j ↦ μ[(A j).indicator 1 | 𝒢 j]
  set B : ℕ → Set Ω := fun j ↦ {ω | ∑ i ∈ range (j + 1), p i ω ≤ δ ω}
  set C : Set Ω := {ω | δ ω < ∑ j ∈ range N, p j ω}
  have hp : ∀ j, StronglyMeasurable[𝒢 j] (p j) := fun j ↦ stronglyMeasurable_condExp
  have hB : ∀ j, MeasurableSet[𝒢 j] (B j) := measurableSet_sum_range_le hp hδm
  have hAint : ∀ j < N, Integrable ((A j).indicator (1 : Ω → ℝ)) μ := fun j hj ↦
    (integrable_const (1 : ℝ)).indicator₀ (hA j hj)
  have hABint : ∀ j ∈ range N, Integrable ((B j).indicator ((A j).indicator (1 : Ω → ℝ))) μ :=
    fun j hj ↦ (hAint j (mem_range.1 hj)).indicator (𝒢.le j _ (hB j))
  have hCint : Integrable (C.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_lt (hδm.measurable.mono (𝒢.le 0) le_rfl)
      (Finset.measurable_fun_sum _ fun j _ ↦ (hp j).measurable.mono (𝒢.le j) le_rfl))
  -- Almost everywhere, every `p j` lies in `[0, 1]`.
  have hp₀ : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ p j ω := ae_all_iff.2 fun j ↦
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (by simp) ω)
  have hp₁ : ∀ᵐ ω ∂μ, ∀ j < N, p j ω ≤ 1 := ae_all_iff.2 fun j ↦ by
    by_cases hj : j < N
    · filter_upwards [condExp_mono (m := 𝒢 j) (hAint j hj) (integrable_const (1 : ℝ))
        (Filter.Eventually.of_forall fun ω ↦ Set.indicator_le_self' (by simp) ω)] with ω hω _
      simpa [condExp_const (𝒢.le j)] using hω
    · exact Filter.Eventually.of_forall fun ω hj' ↦ absurd hj' hj
  -- `P(A j ∩ B j | 𝒢 0) = E[p j 1_{B j} | 𝒢 0]`, as `B j` lies in `𝒢 j`.
  have hstep : ∀ᵐ ω ∂μ, ∀ j < N, μ[(B j).indicator ((A j).indicator 1) | 𝒢 0] ω =
      μ[(B j).indicator (p j) | 𝒢 0] ω := ae_all_iff.2 fun j ↦
    if hj : j < N then
      ((condExp_condExp_of_le (𝒢.mono (Nat.zero_le j)) (𝒢.le j)).symm.trans
        (condExp_congr_ae (condExp_indicator (hAint j hj) (hB j)))).mono fun ω hω _ ↦ hω
    else Filter.Eventually.of_forall fun ω hj' ↦ absurd hj' hj
  -- Take conditional expectations given `𝒢 0` in the covering of the union by the `A j ∩ B j`
  -- and `C`, and bound the stopped sum by `δ`.
  have hcover : (⋃ j ∈ range N, A j).indicator (1 : Ω → ℝ) ≤ᵐ[μ]
      ∑ j ∈ range N, (B j).indicator ((A j).indicator 1) + C.indicator 1 :=
    hp₀.mono fun ω hω ↦ by
      simpa only [Pi.add_apply, Finset.sum_apply] using indicator_biUnion_le_sum_add A p δ N hω
  filter_upwards [condExp_mono (m := 𝒢 0) ((integrable_const (1 : ℝ)).indicator₀
      (Finset.nullMeasurableSet_biUnion _ fun j hj ↦ hA j (mem_range.1 hj)))
      ((integrable_finsetSum' _ hABint).add hCint) hcover,
    condExp_add (integrable_finsetSum' _ hABint) hCint (𝒢 0), condExp_finsetSum hABint (𝒢 0),
    hstep, condExp_finsetSum (s := range N) (f := fun j ↦ (B j).indicator (p j))
      (fun j _ ↦ integrable_condExp.indicator (𝒢.le j _ (hB j))) (𝒢 0),
    condExp_sum_indicator_sum_range_le hp (fun _ ↦ integrable_condExp) hp₀ hp₁ hδm hδ]
    with ω h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₂, Pi.add_apply, h₃, Finset.sum_apply] at h₁
  rw [h₅, Finset.sum_apply] at h₆
  rw [Pi.add_apply]
  refine h₁.trans (add_le_add_left (le_of_eq_of_le ?_ h₆) _)
  exact sum_congr rfl fun j hj ↦ h₄ j (mem_range.1 hj)

/-- **Dvoretzky's inequality**, unconditional form. For measurable events `A 0, …, A (N - 1)`, a
filtration `𝒢` of a probability space and a constant `δ ≥ 0`,
`P(A 0 ∪ ⋯ ∪ A (N - 1)) ≤ δ + P(∑_{j < N} P(A j | 𝒢 j) > δ)`. -/
theorem measureReal_biUnion_le_add [IsProbabilityMeasure μ]
    (hA : ∀ j < N, NullMeasurableSet (A j) μ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real (⋃ j ∈ range N, A j) ≤
      δ + μ.real {ω | δ < ∑ j ∈ range N, μ[(A j).indicator 1 | 𝒢 j] ω} := by
  set C : Set Ω := {ω | δ < ∑ j ∈ range N, μ[(A j).indicator 1 | 𝒢 j] ω}
  have hC : MeasurableSet C := measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun j _ ↦ stronglyMeasurable_condExp.measurable.mono (𝒢.le j)
      le_rfl)
  have hU : NullMeasurableSet (⋃ j ∈ range N, A j) μ :=
    Finset.nullMeasurableSet_biUnion _ fun j hj ↦ hA j (mem_range.1 hj)
  have h := integral_mono_ae integrable_condExp (integrable_const δ |>.add integrable_condExp)
    (condExp_indicator_biUnion_le (μ := μ) (𝒢 := 𝒢) hA stronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ hδ))
  have hU1 : ∫ ω, (⋃ j ∈ range N, A j).indicator (1 : Ω → ℝ) ω ∂μ =
      μ.real (⋃ j ∈ range N, A j) := by
    rw [integral_indicator₀ hU]
    simp
  rwa [integral_add' (integrable_const δ) integrable_condExp, integral_condExp (𝒢.le 0),
    integral_condExp (𝒢.le 0), hU1, integral_indicator_one hC,
    integral_const, probReal_univ, one_smul] at h

/-! ### The conditional Lindeberg condition controls the maxima -/

/-- **Conditional Chebyshev inequality on the tail.** For a square-integrable `Y`, a σ-algebra `m`
and `ε > 0`, `P(|Y| > ε | m) ≤ ε⁻² E[Y² 1{|Y| > ε} | m]` almost everywhere. -/
theorem condExp_indicator_lt_abs_le {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) {ε : ℝ} (hε : 0 < ε) :
    μ[{ω | ε < |Y ω|}.indicator 1 | m] ≤ᵐ[μ]
      (ε ^ 2)⁻¹ • μ[{ω | ε < |Y ω|}.indicator (fun ω ↦ Y ω ^ 2) | m] := by
  have hs : NullMeasurableSet {ω | ε < |Y ω|} μ :=
    aestronglyMeasurable_const.nullMeasurableSet_lt
      (continuous_abs.comp_aestronglyMeasurable hY.aestronglyMeasurable)
  have hpt : {ω | ε < |Y ω|}.indicator (1 : Ω → ℝ) ≤
      (ε ^ 2)⁻¹ • {ω | ε < |Y ω|}.indicator (fun ω ↦ Y ω ^ 2) := fun ω ↦ by
    by_cases hω : ω ∈ {ω | ε < |Y ω|}
    · rw [Pi.smul_apply, Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply,
        smul_eq_mul, le_inv_mul_iff₀ (by positivity), mul_one, ← sq_abs (Y ω)]
      exact pow_le_pow_left₀ hε.le (le_of_lt hω) 2
    · simp [Set.indicator_of_notMem hω]
  -- The bound also shows that the indicator is integrable, without finiteness of `μ`.
  have hint : Integrable ((ε ^ 2)⁻¹ • {ω | ε < |Y ω|}.indicator (fun ω ↦ Y ω ^ 2)) μ :=
    (hY.integrable_sq.indicator₀ hs).smul _
  have hint₁ : Integrable ({ω | ε < |Y ω|}.indicator (1 : Ω → ℝ)) μ :=
    hint.mono' (aestronglyMeasurable_const.indicator₀ hs) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Set.indicator_nonneg (f := (1 : Ω → ℝ)) (fun _ _ ↦ zero_le_one) ω)]
      exact hpt ω)
  filter_upwards [condExp_mono (m := m) hint₁ hint (Filter.Eventually.of_forall hpt),
    condExp_smul (m := m) (ε ^ 2)⁻¹ ({ω | ε < |Y ω|}.indicator (fun ω ↦ Y ω ^ 2))]
    with ω h₁ h₂
  rwa [h₂] at h₁

/-- If the maximum of `|Y j|`, `j < K`, is at least `ε` and `a < ε`, then some `|Y j|` exceeds `a`.
-/
private lemma setOf_le_edist_sup_nnnorm_subset {K : ℕ} {Y : ℕ → Ω → ℝ} {ε : ENNReal} {a : ℝ}
    (ha : 0 ≤ a) (haε : a < ε.toReal) :
    {ω | ε ≤ edist ((range K).sup fun j ↦ ‖Y j ω‖₊) ((0 : Ω → NNReal) ω)} ⊆
      ⋃ j ∈ range K, {ω | a < |Y j ω|} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, edist_nndist, NNReal.nndist_zero_eq_val'] at hω
  have hlt : a.toNNReal < (range K).sup fun j ↦ ‖Y j ω‖₊ := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ha]
    have := ENNReal.toReal_mono ENNReal.coe_ne_top hω
    rw [ENNReal.coe_toReal] at this
    exact haε.trans_le this
  obtain ⟨j, hj, hjlt⟩ := Finset.lt_sup_iff.1 hlt
  refine Set.mem_iUnion₂.2 ⟨j, hj, ?_⟩
  rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ha, coe_nnNorm, Real.norm_eq_abs] at hjlt

/-- Summing the conditional Chebyshev inequality over a row: the sum of the conditional
probabilities `P(|Y j| > a | ℱ j)` exceeds `d` only where the conditional Lindeberg sum at level `a`
is at least `d a²`. -/
private lemma measure_lt_sum_condExp_indicator_le {ℱ : Filtration ℕ m₀}
    {K : ℕ} {Y : ℕ → Ω → ℝ} (hY : ∀ j < K, MemLp (Y j) 2 μ) {a : ℝ} (ha : 0 < a) (d : ℝ) :
    μ {ω | d < ∑ j ∈ range K, μ[{ω | a < |Y j ω|}.indicator 1 | ℱ j] ω} ≤
      μ {ω | ENNReal.ofReal (d * a ^ 2) ≤ edist
        ((∑ j ∈ range K, μ[{ω | a < |Y j ω|}.indicator (fun ω ↦ Y j ω ^ 2) | ℱ j]) ω)
        ((0 : Ω → ℝ) ω)} := by
  have hcheb := ae_all_iff.2 fun j ↦ (show ∀ᵐ ω ∂μ, j < K → _ from
    if hj : j < K then
      (condExp_indicator_lt_abs_le (m := ℱ j) (hY j hj) ha).mono fun ω hω _ ↦ hω
    else Filter.Eventually.of_forall fun ω hj' ↦ absurd hj' hj)
  refine measure_mono_ae ?_
  filter_upwards [hcheb] with ω hω hωd
  simp only [Finset.sum_apply, Pi.zero_apply, edist_dist, Real.dist_eq, sub_zero] at hωd ⊢
  refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans' ?_)
  have := hωd.trans_le (sum_le_sum fun j hj ↦ hω j (mem_range.1 hj))
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [← mul_sum, lt_inv_mul_iff₀ (by positivity)] at this
  linarith

/-- **The conditional Lindeberg condition controls the maxima.** Let `X` be an array of
square-integrable random variables on a probability space, with rows `X n 0, …, X n (k n - 1)` and
row filtrations `ℱ n`. If for every `ε > 0` the conditional Lindeberg sums
`∑_{j < k n} E[(X n j)² 1{|X n j| > ε} | ℱ n j]` tend to `0` in probability, then so do the row
maxima `maxⱼ |X n j|`. -/
theorem tendstoInMeasure_sup_nnnorm_of_condExp_lindeberg [IsProbabilityMeasure μ]
    {ℱ : ℕ → Filtration ℕ m₀} {k : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ n, ∀ j < k n, MemLp (X n j) 2 μ)
    (hL : ∀ ε : ℝ, 0 < ε → TendstoInMeasure μ (fun n ↦ ∑ j ∈ range (k n),
      μ[{ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) | ℱ n j]) atTop 0) :
    TendstoInMeasure μ (fun n ω ↦ (range (k n)).sup fun j ↦ ‖X n j ω‖₊) atTop 0 := by
  refine tendstoInMeasure_of_ne_top fun ε hε hεtop ↦ ?_
  have hε' := ENNReal.toReal_pos hε.ne' hεtop
  -- Entries above `a = ε / 2` cover the event that the maximum is at least `ε`, and by Dvoretzky's
  -- inequality the union of these events has probability at most `d + P(∑ⱼ P(|X n j| > a | ℱ n j)
  -- > d)`, where the second term is at most `d` for large `n` by conditional Chebyshev.
  set a : ℝ := ε.toReal / 2 with ha_def
  have ha : 0 < a := by positivity
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases eq_or_ne η ⊤ with rfl | hηtop
  · exact Filter.Eventually.of_forall fun _ ↦ le_top
  set d : ℝ := η.toReal / 2 with hd_def
  have hd : 0 < d := by have := ENNReal.toReal_pos hη.ne' hηtop; positivity
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hL a ha (ENNReal.ofReal (d * a ^ 2))
    (ENNReal.ofReal_pos.2 (by positivity))) (ENNReal.ofReal d) (ENNReal.ofReal_pos.2 hd)]
    with n hn
  have hA : ∀ j < k n, NullMeasurableSet {ω | a < |X n j ω|} μ := fun j hj ↦
    aestronglyMeasurable_const.nullMeasurableSet_lt
      (continuous_abs.comp_aestronglyMeasurable (hX n j hj).aestronglyMeasurable)
  calc μ {ω | ε ≤ edist ((range (k n)).sup fun j ↦ ‖X n j ω‖₊) ((0 : Ω → NNReal) ω)}
      ≤ μ (⋃ j ∈ range (k n), {ω | a < |X n j ω|}) :=
        measure_mono (setOf_le_edist_sup_nnnorm_subset ha.le (by linarith))
    _ = ENNReal.ofReal (μ.real (⋃ j ∈ range (k n), {ω | a < |X n j ω|})) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (d + μ.real {ω | d < ∑ j ∈ range (k n),
          μ[{ω | a < |X n j ω|}.indicator 1 | ℱ n j] ω}) :=
      ENNReal.ofReal_le_ofReal (measureReal_biUnion_le_add hA hd.le)
    _ ≤ ENNReal.ofReal d + ENNReal.ofReal d := by
      rw [ENNReal.ofReal_add hd.le measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _)]
      gcongr
      exact (measure_lt_sum_condExp_indicator_le (hX n) ha d).trans hn
    _ = η := by
      rw [← ENNReal.ofReal_add hd.le hd.le, hd_def, add_halves, ENNReal.ofReal_toReal hηtop]

end MeasureTheory

end TauCeti
