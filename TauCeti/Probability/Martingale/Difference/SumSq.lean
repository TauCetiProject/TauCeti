/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Martingale.Difference.Series
import TauCeti.Probability.Martingale.Dvoretzky
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Process.Stopping

/-!
# Sums of squares and conditional variances

Let `X n j`, `j < k n`, be an array of square-integrable random variables on a probability space,
where entry `j` of row `n` is measurable for the next σ-algebra `ℱ n (j + 1)` of a row filtration
`ℱ n`. Its sums of squares `∑ⱼ (X n j) ^ 2` and its sums of conditional variances
`Vₙ = ∑ⱼ E[(X n j) ^ 2 | ℱ n j]` are asymptotically equivalent under the conditional Lindeberg
condition: if the `Vₙ` are bounded in probability and for every `ε > 0` the conditional Lindeberg
sums `∑ⱼ E[(X n j) ^ 2 1{|X n j| > ε} | ℱ n j]` tend to `0` in probability, then
`∑ⱼ (X n j) ^ 2 - Vₙ` tends to `0` in probability
(`TauCeti.MeasureTheory.tendstoInMeasure_sum_sq_sub_sum_condExp_sq`). For a martingale difference
array the `Vₙ` are the sums of the conditional variances of the entries, and this comparison
turns McLeish's central limit theorem, stated with the sums of squares, into the martingale central
limit theorem stated with the conditional variances. No martingale property is needed for the
comparison itself.

The proof splits each square at a level `ε` into the truncated part
`W = (X n j) ^ 2 1{|X n j| ≤ ε}` and the tail `U = (X n j) ^ 2 1{|X n j| > ε}`.

* The tail terms and their conditional expectations tend to `0` in probability: the second by
  hypothesis, the first because they vanish unless the row maximum `maxⱼ |X n j|` exceeds `ε`,
  which tends to `0` in probability by Dvoretzky's inequality
  (`TauCeti.MeasureTheory.tendstoInMeasure_sup_nnnorm_of_condExp_lindeberg`).
* The centred truncated terms `W - E[W | ℱ n j]` are martingale differences with values in
  `[-ε², ε²]`. Stopped before the partial sums of the `E[W | ℱ n j]` exceed a level `c`, their sum
  has second moment at most `2 ε² c`; this is
  `TauCeti.MeasureTheory.measure_le_abs_sum_sub_condExp_le`, a bound of Lenglart type for sums of
  bounded nonnegative adapted terms centred at their conditional means.

## Main results

* `TauCeti.MeasureTheory.measure_le_abs_sum_sub_condExp_le`: for adapted `W j` with values in
  `[0, a]`, the sum of `W j - E[W j | 𝒢 j]` over `j < N` is at least `η` in absolute value with
  probability at most `P(∑ⱼ E[W j | 𝒢 j] > c) + 2 a c / η²`.
* `TauCeti.MeasureTheory.tendstoInMeasure_sum_sq_sub_sum_condExp_sq`: the sums of squares and the
  sums of conditional second moments of an adapted square-integrable array are asymptotically
  equivalent in probability under the conditional Lindeberg condition.

## References

* P. Hall and C. C. Heyde, *Martingale Limit Theory and Its Application*, Academic Press, 1980,
  §2.4 and §3.2.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, §8.2.
* E. Lenglart, *Relation de domination entre deux processus*, Ann. Inst. H. Poincaré Sect. B 13
  (1977), 171–179.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### A stopped Chebyshev bound for centred bounded adapted sums -/

section Stopped

variable {𝒢 : Filtration ℕ m₀} {W : ℕ → Ω → ℝ} {a : ℝ}

/-- On an event `B`, the centred term `w - q` of two functions with values in `[0, a]` has
square at most `a (w + q)`. -/
private lemma sq_indicator_sub_le {B : Set Ω} {w q : Ω → ℝ} {ω : Ω} (hw : w ω ∈ Set.Icc 0 a)
    (hq : q ω ∈ Set.Icc 0 a) :
    B.indicator (w - q) ω ^ 2 ≤ a * (B.indicator w ω + B.indicator q ω) := by
  by_cases hω : ω ∈ B
  · simp only [Set.indicator_of_mem hω, Pi.sub_apply]
    nlinarith [hw.1, hw.2, hq.1, hq.2]
  · simp [Set.indicator_of_notMem hω]

/-- A function `w` with values in `[0, a]`, centred at its conditional expectation given `𝒢 j` and
restricted to an event `B` of `𝒢 j`, is square integrable. -/
private lemma memLp_indicator_sub_condExp [IsFiniteMeasure μ] {j : ℕ} {w : Ω → ℝ} {B : Set Ω}
    (hB : MeasurableSet[𝒢 j] B) (hw : AEStronglyMeasurable w μ) (hwa : ∀ᵐ ω ∂μ, w ω ∈ Set.Icc 0 a)
    (hqa : ∀ᵐ ω ∂μ, μ[w | 𝒢 j] ω ∈ Set.Icc 0 a) :
    MemLp (B.indicator (w - μ[w | 𝒢 j])) 2 μ := by
  refine MemLp.of_bound ((hw.sub (stronglyMeasurable_condExp.mono (𝒢.le j)).aestronglyMeasurable)
    |>.indicator (𝒢.le j _ hB)) a ?_
  filter_upwards [hwa, hqa] with ω hw hq
  refine (norm_indicator_le_norm_self _ _).trans ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> linarith [hw.1, hw.2, hq.1, hq.2]

/-- On an event `B` of `𝒢 j`, the centred term `w - E[w | 𝒢 j]` of a function `w` with values in
`[0, a]` has second moment at most `2 a ∫_B E[w | 𝒢 j]`. -/
private lemma integral_sq_indicator_sub_condExp_le [IsFiniteMeasure μ] {j : ℕ} {w : Ω → ℝ}
    {B : Set Ω} (hB : MeasurableSet[𝒢 j] B) (hw : Integrable w μ)
    (hwa : ∀ᵐ ω ∂μ, w ω ∈ Set.Icc 0 a) (hqa : ∀ᵐ ω ∂μ, μ[w | 𝒢 j] ω ∈ Set.Icc 0 a) :
    ∫ ω, B.indicator (w - μ[w | 𝒢 j]) ω ^ 2 ∂μ ≤ 2 * a * ∫ ω, B.indicator (μ[w | 𝒢 j]) ω ∂μ := by
  have hBm : MeasurableSet B := 𝒢.le j _ hB
  have hBw : ∫ ω, B.indicator w ω ∂μ = ∫ ω, B.indicator (μ[w | 𝒢 j]) ω ∂μ := by
    rw [integral_indicator hBm, integral_indicator hBm, setIntegral_condExp (𝒢.le j) hw hB]
  calc ∫ ω, B.indicator (w - μ[w | 𝒢 j]) ω ^ 2 ∂μ
      ≤ ∫ ω, a * (B.indicator w ω + B.indicator (μ[w | 𝒢 j]) ω) ∂μ := by
        refine integral_mono_ae
          (memLp_indicator_sub_condExp hB hw.aestronglyMeasurable hwa hqa).integrable_sq
          (((hw.indicator hBm).add (integrable_condExp.indicator hBm)).const_mul a) ?_
        filter_upwards [hwa, hqa] with ω hw hq
        exact sq_indicator_sub_le hw hq
    _ = 2 * a * ∫ ω, B.indicator (μ[w | 𝒢 j]) ω ∂μ := by
        rw [integral_const_mul, integral_add (hw.indicator hBm)
          (integrable_condExp.indicator hBm), hBw]
        ring

/-- The centred terms `W j - E[W j | 𝒢 j]` of an adapted sequence with values in `[0, a]`,
stopped before the partial sums of the conditional means `E[W i | 𝒢 i]` exceed `c ≥ 0`, are
square-integrable martingale differences whose sum over `j < N` has second moment at most
`2 a c`. -/
private lemma integral_sq_sum_indicator_sub_condExp_le [IsProbabilityMeasure μ]
    (hWm : ∀ j, StronglyMeasurable[𝒢 (j + 1)] (W j)) (hWint : ∀ j, Integrable (W j) μ)
    (hW : ∀ j, ∀ᵐ ω ∂μ, W j ω ∈ Set.Icc 0 a) (hqW : ∀ j, ∀ᵐ ω ∂μ, μ[W j | 𝒢 j] ω ∈ Set.Icc 0 a)
    (ha : 0 ≤ a) (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, (∑ j ∈ range N, {ω | ∑ i ∈ range (j + 1), μ[W i | 𝒢 i] ω ≤ c}.indicator
      (W j - μ[W j | 𝒢 j]) ω) ^ 2 ∂μ ≤ 2 * a * c := by
  set q : ℕ → Ω → ℝ := fun j ↦ μ[W j | 𝒢 j]
  set B : ℕ → Set Ω := fun j ↦ {ω | ∑ i ∈ range (j + 1), q i ω ≤ c}
  have hq : ∀ j, StronglyMeasurable[𝒢 j] (q j) := fun j ↦ stronglyMeasurable_condExp
  have hB : ∀ j, MeasurableSet[𝒢 j] (B j) := fun j ↦
    measurableSet_sum_range_le hq stronglyMeasurable_const
  -- The stopped centred terms are square-integrable martingale differences, hence orthogonal.
  have hDm : ∀ j, StronglyMeasurable[𝒢 (j + 1)] ((B j).indicator (W j - q j)) := fun j ↦
    ((hWm j).sub ((hq j).mono (𝒢.mono j.le_succ))).indicator (𝒢.mono j.le_succ _ (hB j))
  have hDc : ∀ j, μ[(B j).indicator (W j - q j) | 𝒢 j] =ᵐ[μ] 0 := fun j ↦ by
    -- `E[W j - q j | 𝒢 j] = q j - q j`, as `q j` is `𝒢 j`-measurable.
    have hqq : μ[q j | 𝒢 j] = q j :=
      condExp_of_stronglyMeasurable (𝒢.le j) (hq j) integrable_condExp
    filter_upwards [condExp_indicator ((hWint j).sub integrable_condExp) (hB j),
      condExp_sub (m := 𝒢 j) (hWint j) (integrable_condExp (f := W j))] with ω h₁ h₂
    rw [h₁, Set.indicator_apply, h₂, hqq]
    simp [q]
  rw [integral_sq_sum_range_of_condExp_eq_zero hDm (fun j ↦ memLp_indicator_sub_condExp
    (hB j) (hWint j).aestronglyMeasurable (hW j) (hqW j)) hDc N]
  -- Each term is at most `2 a E[q j 1_{B j}]`, and the stopped sum of the `q j` is at most `c`.
  calc ∑ j ∈ range N, ∫ ω, (B j).indicator (W j - q j) ω ^ 2 ∂μ
      ≤ ∑ j ∈ range N, 2 * a * ∫ ω, (B j).indicator (q j) ω ∂μ := sum_le_sum fun j _ ↦
        integral_sq_indicator_sub_condExp_le (hB j) (hWint j) (hW j) (hqW j)
    _ = 2 * a * ∫ ω, ∑ j ∈ range N, (B j).indicator (q j) ω ∂μ := by
        rw [← mul_sum, integral_finsetSum _ fun j _ ↦
          integrable_condExp.indicator (𝒢.le j _ (hB j))]
    _ ≤ 2 * a * ∫ _, c ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_finsetSum _ fun j _ ↦
          integrable_condExp.indicator (𝒢.le j _ (hB j))) (integrable_const c) ?_) (by positivity)
        filter_upwards [ae_all_iff.2 hqW] with ω hω
        convert sum_range_ite_sum_le_le (fun j ↦ (hω j).1) hc N using 2 with j
        simp [B, q, Set.indicator_apply]
    _ = 2 * a * c := by simp

/-- **A stopped Chebyshev bound for centred bounded adapted sums.** Let `W j` be adapted to a
filtration `𝒢` in the sense that `W j` is `𝒢 (j + 1)`-measurable, with values in `[0, a]` almost
everywhere, and let `q j = E[W j | 𝒢 j]`. For every level `c` and every `η > 0`,
`P(|∑_{j < N} (W j - q j)| ≥ η) ≤ P(∑_{j < N} q j > c) + 2 a c / η²`. The sum of the centred
terms is thus controlled in probability by the sum of the conditional means. -/
theorem measure_le_abs_sum_sub_condExp_le [IsProbabilityMeasure μ]
    (hWm : ∀ j, StronglyMeasurable[𝒢 (j + 1)] (W j)) (hW : ∀ j, ∀ᵐ ω ∂μ, W j ω ∈ Set.Icc 0 a)
    (N : ℕ) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    μ {ω | η ≤ |∑ j ∈ range N, (W j ω - μ[W j | 𝒢 j] ω)|} ≤
      μ {ω | c < ∑ j ∈ range N, μ[W j | 𝒢 j] ω} + ENNReal.ofReal (2 * a * c / η ^ 2) := by
  have hWint : ∀ j, Integrable (W j) μ := fun j ↦
    Integrable.of_bound ((hWm j).mono (𝒢.le _)).aestronglyMeasurable a <| (hW j).mono
      fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2
  have hqW : ∀ j, ∀ᵐ ω ∂μ, μ[W j | 𝒢 j] ω ∈ Set.Icc 0 a := fun j ↦ by
    filter_upwards [condExp_nonneg (m := 𝒢 j) ((hW j).mono fun ω hω ↦ hω.1),
      condExp_mono (m := 𝒢 j) (hWint j) (integrable_const a) ((hW j).mono fun ω hω ↦ hω.2)]
      with ω h₀ h₁
    exact ⟨h₀, by simpa [condExp_const (𝒢.le j)] using h₁⟩
  -- For `c < 0` the event `{∑_{j < N} q j > c}` has full measure.
  rcases lt_or_ge c 0 with hc | hc
  · refine le_add_right (measure_mono_ae ?_)
    filter_upwards [ae_all_iff.2 hqW] with ω hω _
    exact hc.trans_le (sum_nonneg fun j _ ↦ (hω j).1)
  have ha : 0 ≤ a := by
    have := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
    obtain ⟨ω, hω⟩ := (hW 0).exists
    exact hω.1.trans hω.2
  -- Outside `{∑_{j < N} q j > c}` every stopping event holds, and the sum agrees with the stopped
  -- sum, to which Chebyshev's inequality applies.
  set D : ℕ → Ω → ℝ := fun j ↦
    {ω | ∑ i ∈ range (j + 1), μ[W i | 𝒢 i] ω ≤ c}.indicator (W j - μ[W j | 𝒢 j])
  have hcover : {ω | η ≤ |∑ j ∈ range N, (W j ω - μ[W j | 𝒢 j] ω)|} ≤ᵐ[μ]
      ({ω | c < ∑ j ∈ range N, μ[W j | 𝒢 j] ω} ∪ {ω | η ≤ |∑ j ∈ range N, D j ω|} : Set Ω) := by
    filter_upwards [ae_all_iff.2 hqW] with ω hω hmem
    by_cases hω' : c < ∑ j ∈ range N, μ[W j | 𝒢 j] ω
    · exact Or.inl hω'
    refine Or.inr ?_
    have hagree : ∑ j ∈ range N, D j ω = ∑ j ∈ range N, (W j ω - μ[W j | 𝒢 j] ω) :=
      sum_congr rfl fun j hj ↦ Set.indicator_of_mem ((sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 (mem_range.1 hj)) fun i _ _ ↦ (hω i).1).trans (not_lt.1 hω')) _
    simpa [hagree] using hmem
  have hSint : Integrable (fun ω ↦ |∑ j ∈ range N, D j ω| ^ 2) μ := by
    simpa only [sq_abs] using (memLp_finsetSum _ fun j _ ↦ memLp_indicator_sub_condExp
      (measurableSet_sum_range_le (fun _ ↦ stronglyMeasurable_condExp) stronglyMeasurable_const)
      (hWint j).aestronglyMeasurable (hW j) (hqW j)).integrable_sq
  calc _ ≤ μ ({ω | c < ∑ j ∈ range N, μ[W j | 𝒢 j] ω} ∪ {ω | η ≤ |∑ j ∈ range N, D j ω|}) :=
        measure_mono_ae hcover
    _ ≤ μ {ω | c < ∑ j ∈ range N, μ[W j | 𝒢 j] ω} + μ {ω | η ≤ |∑ j ∈ range N, D j ω|} :=
        measure_union_le _ _
    _ ≤ _ := by
        gcongr
        refine (meas_ge_le_integral_sq_div_sq hSint hη).trans (ENNReal.ofReal_le_ofReal ?_)
        simp only [sq_abs]
        gcongr
        exact integral_sq_sum_indicator_sub_condExp_le hWm hWint hW hqW ha N hc

end Stopped

/-! ### Sums of squares and conditional variances -/

section Array

variable {ℱ : ℕ → Filtration ℕ m₀} {k : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ}

/-- Under the conditional Lindeberg condition, the tails `∑ⱼ (X n j) ^ 2 1{|X n j| > ε}` of the
sums of squares tend to `0` in probability: they vanish unless the row maximum exceeds `ε`. -/
private lemma tendstoInMeasure_sum_indicator_sq [IsProbabilityMeasure μ]
    (hX : ∀ n, ∀ j < k n, MemLp (X n j) 2 μ)
    (hL : ∀ ε : ℝ, 0 < ε → TendstoInMeasure μ (fun n ↦ ∑ j ∈ range (k n),
      μ[{ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) | ℱ n j]) atTop 0)
    {ε : ℝ} (hε : 0 < ε) :
    TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (k n),
      {ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) ω) atTop 0 := by
  have hmax := tendstoInMeasure_iff_norm.1
    (tendstoInMeasure_sup_nnnorm_of_condExp_lindeberg hX hL) ε hε
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
    (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
  have hsum : ∑ j ∈ range (k n), {ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) ω ≠ 0 :=
    fun h ↦ by rw [h, norm_zero] at hω; exact hη.not_ge hω
  obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero hsum
  have hεj : ε < |X n j ω| := by
    by_contra h
    exact hne (Set.indicator_of_notMem h _)
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  calc ε ≤ |X n j ω| := hεj.le
    _ = (‖X n j ω‖₊ : ℝ) := by rw [coe_nnNorm, Real.norm_eq_abs]
    _ ≤ _ := NNReal.coe_le_coe.2 (le_sup (f := fun j ↦ ‖X n j ω‖₊) hj)

/-- The squares of the entries of row `n` truncated at the level `ε`,
`(X n j) ^ 2 1{|X n j| ≤ ε}`, extended by `0` beyond the row. -/
private noncomputable def truncSq (k : ℕ → ℕ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ε : ℝ) (j : ℕ) :
    Ω → ℝ :=
  if j < k n then {ω | |X n j ω| ≤ ε}.indicator fun ω ↦ X n j ω ^ 2 else 0

/-- The truncated squares are adapted: entry `j` is `ℱ n (j + 1)`-measurable. -/
private lemma stronglyMeasurable_truncSq
    (hXm : ∀ ⦃n j : ℕ⦄, j < k n → StronglyMeasurable[ℱ n (j + 1)] (X n j)) (n : ℕ) (ε : ℝ)
    (j : ℕ) : StronglyMeasurable[ℱ n (j + 1)] (truncSq k X n ε j) := by
  by_cases hj : j < k n
  · simp only [truncSq, hj, ↓reduceIte]
    exact ((hXm hj).pow 2).indicator
      (measurableSet_le (continuous_abs.measurable.comp (hXm hj).measurable) measurable_const)
  · simpa only [truncSq, hj, ↓reduceIte] using stronglyMeasurable_zero

/-- The truncated squares take values in `[0, ε²]`. -/
private lemma truncSq_mem_Icc (n : ℕ) (ε : ℝ) (j : ℕ) (ω : Ω) :
    truncSq k X n ε j ω ∈ Set.Icc 0 (ε ^ 2) := by
  by_cases hj : j < k n
  · by_cases h : |X n j ω| ≤ ε
    · simp only [truncSq, hj, ↓reduceIte,
        Set.indicator_of_mem (show ω ∈ {ω | |X n j ω| ≤ ε} from h)]
      exact ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2⟩
    · simp only [truncSq, hj, ↓reduceIte,
        Set.indicator_of_notMem (show ω ∉ {ω | |X n j ω| ≤ ε} from h)]
      exact ⟨le_rfl, sq_nonneg _⟩
  · simp only [truncSq, hj, ↓reduceIte, Pi.zero_apply]
    exact ⟨le_rfl, sq_nonneg _⟩

/-- On row `n`, each square splits into its truncated part and its tail
`U j = (X n j) ^ 2 1{|X n j| > ε}`, and almost everywhere so do their conditional expectations,
that of the tail being nonnegative. -/
private lemma ae_sq_eq_truncSq_add
    (hXm : ∀ ⦃n j : ℕ⦄, j < k n → StronglyMeasurable[ℱ n (j + 1)] (X n j))
    (hX : ∀ n, ∀ j < k n, MemLp (X n j) 2 μ) (n : ℕ) (ε : ℝ) :
    ∀ᵐ ω ∂μ, ∀ j ∈ range (k n),
      X n j ω ^ 2 = truncSq k X n ε j ω + {ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) ω ∧
      μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω = μ[truncSq k X n ε j | ℱ n j] ω +
        μ[{ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) | ℱ n j] ω ∧
      0 ≤ μ[{ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) | ℱ n j] ω := by
  refine (eventually_all_finset _).2 fun j hj ↦ ?_
  have hj' := mem_range.1 hj
  set U : Ω → ℝ := {ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2)
  have hXm₀ : Measurable (X n j) := (hXm hj').measurable.mono ((ℱ n).le _) le_rfl
  have hXTU : (fun ω ↦ X n j ω ^ 2) = truncSq k X n ε j + U := funext fun ω ↦ by
    by_cases h : ε < |X n j ω|
    · simp [truncSq, hj', U, h, h.not_ge]
    · simp [truncSq, hj', U, h, not_lt.1 h]
  have hTint : Integrable (truncSq k X n ε j) μ := by
    simp only [truncSq, hj', ↓reduceIte]
    exact (hX n j hj').integrable_sq.indicator
      (measurableSet_le (continuous_abs.measurable.comp hXm₀) measurable_const)
  have hUint : Integrable U μ := (hX n j hj').integrable_sq.indicator
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hXm₀))
  filter_upwards [condExp_add hTint hUint (ℱ n j), condExp_nonneg (m := ℱ n j)
    (.of_forall fun ω ↦ Set.indicator_nonneg (fun ω _ ↦ sq_nonneg (X n j ω)) ω : 0 ≤ᵐ[μ] U)]
    with ω h₁ h₂
  exact ⟨congrFun hXTU ω, by rw [hXTU, h₁, Pi.add_apply], h₂⟩

/-- The bound of one row behind `tendstoInMeasure_sum_sq_sub_sum_condExp_sq`: at a truncation
level `ε`, the probability that `∑ⱼ (X n j) ^ 2` and `Vₙ = ∑ⱼ E[(X n j) ^ 2 | ℱ n j]` differ by at
least `η` is at most `P(Vₙ > c) + 2 ε² c / (η / 2)²` plus the probability that the tail part
`∑ⱼ (U j - E[U j | ℱ n j])`, `U j = (X n j) ^ 2 1{|X n j| > ε}`, is at least `η / 2`. -/
private lemma measure_le_abs_sum_sq_sub_le [IsProbabilityMeasure μ]
    (hXm : ∀ ⦃n j : ℕ⦄, j < k n → StronglyMeasurable[ℱ n (j + 1)] (X n j))
    (hX : ∀ n, ∀ j < k n, MemLp (X n j) 2 μ) (n : ℕ) (ε c : ℝ) {η : ℝ} (hη : 0 < η) :
    μ {ω | η ≤ |∑ j ∈ range (k n), X n j ω ^ 2 -
        ∑ j ∈ range (k n), μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω|} ≤
      μ {ω | c < ∑ j ∈ range (k n), μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω} +
        ENNReal.ofReal (2 * ε ^ 2 * c / (η / 2) ^ 2) +
      μ {ω | η / 2 ≤ |∑ j ∈ range (k n), {ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) ω -
        (∑ j ∈ range (k n),
          μ[{ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) | ℱ n j]) ω|} := by
  set T := truncSq k X n ε
  set U : ℕ → Ω → ℝ := fun j ↦ {ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2)
  have hsplit := ae_sq_eq_truncSq_add (μ := μ) hXm hX n ε
  -- `∑ⱼ (X n j) ^ 2 - Vₙ` is the sum of the centred truncated part and the centred tail part, so
  -- one of them is at least `η / 2` in absolute value whenever the difference is at least `η`.
  have hcover : {ω | η ≤ |∑ j ∈ range (k n), X n j ω ^ 2 -
      ∑ j ∈ range (k n), μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω|} ≤ᵐ[μ]
      ({ω | η / 2 ≤ |∑ j ∈ range (k n), (T j ω - μ[T j | ℱ n j] ω)|} ∪
        {ω | η / 2 ≤ |∑ j ∈ range (k n), U j ω - (∑ j ∈ range (k n), μ[U j | ℱ n j]) ω|} :
          Set Ω) := by
    filter_upwards [hsplit] with ω hω hmem
    have hsum : ∑ j ∈ range (k n), X n j ω ^ 2 -
        ∑ j ∈ range (k n), μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω =
        ∑ j ∈ range (k n), (T j ω - μ[T j | ℱ n j] ω) +
          (∑ j ∈ range (k n), U j ω - (∑ j ∈ range (k n), μ[U j | ℱ n j]) ω) := by
      rw [sum_congr rfl fun j hj ↦ (hω j hj).1, sum_congr rfl fun j hj ↦ (hω j hj).2.1,
        Finset.sum_apply, sum_add_distrib, sum_add_distrib, sum_sub_distrib]
      ring
    simp only [hsum] at hmem
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
    linarith [abs_add_le (∑ j ∈ range (k n), (T j ω - μ[T j | ℱ n j] ω))
      (∑ j ∈ range (k n), U j ω - (∑ j ∈ range (k n), μ[U j | ℱ n j]) ω)]
  -- The sum of the conditional means of the truncated parts is at most `Vₙ`.
  have hle : {ω | c < ∑ j ∈ range (k n), μ[T j | ℱ n j] ω} ≤ᵐ[μ]
      {ω | c < ∑ j ∈ range (k n), μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω} := by
    filter_upwards [hsplit] with ω hω hmem
    refine lt_of_lt_of_le hmem (sum_le_sum fun j hj ↦ ?_)
    rw [(hω j hj).2.1]
    linarith [(hω j hj).2.2]
  calc _ ≤ μ ({ω | η / 2 ≤ |∑ j ∈ range (k n), (T j ω - μ[T j | ℱ n j] ω)|} ∪
        {ω | η / 2 ≤ |∑ j ∈ range (k n), U j ω - (∑ j ∈ range (k n), μ[U j | ℱ n j]) ω|}) :=
        measure_mono_ae hcover
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by
        gcongr
        exact (measure_le_abs_sum_sub_condExp_le (𝒢 := ℱ n) (stronglyMeasurable_truncSq hXm n ε)
          (fun j ↦ .of_forall (truncSq_mem_Icc n ε j)) (k n) c (half_pos hη)).trans
          (add_le_add_left (measure_mono_ae hle) _)

/-- **Sums of squares and conditional variances.** Let `X n j`, `j < k n`, be an array of
square-integrable random variables on a probability space, with entry `j` of row `n` measurable
for the σ-algebra `ℱ n (j + 1)` of a row filtration `ℱ n`, and let
`Vₙ = ∑ⱼ E[(X n j) ^ 2 | ℱ n j]`. Suppose that the `Vₙ` are bounded in probability (for every
`δ > 0` some `c` has `P(Vₙ > c) ≤ δ` for all large `n`) and that for every `ε > 0` the conditional
Lindeberg sums `∑ⱼ E[(X n j) ^ 2 1{|X n j| > ε} | ℱ n j]` tend to `0` in probability. Then
`∑ⱼ (X n j) ^ 2 - Vₙ` tends to `0` in probability. For a martingale difference array, `Vₙ` is the
sum of the conditional variances of the entries of row `n`. -/
theorem tendstoInMeasure_sum_sq_sub_sum_condExp_sq [IsProbabilityMeasure μ]
    (hXm : ∀ ⦃n j : ℕ⦄, j < k n → StronglyMeasurable[ℱ n (j + 1)] (X n j))
    (hX : ∀ n, ∀ j < k n, MemLp (X n j) 2 μ)
    (hV : ∀ δ : ℝ≥0∞, 0 < δ → ∃ c : ℝ, ∀ᶠ n in atTop,
      μ {ω | c < ∑ j ∈ range (k n), μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω} ≤ δ)
    (hL : ∀ ε : ℝ, 0 < ε → TendstoInMeasure μ (fun n ↦ ∑ j ∈ range (k n),
      μ[{ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) | ℱ n j]) atTop 0) :
    TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (k n), X n j ω ^ 2 -
      ∑ j ∈ range (k n), μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδtop
  · exact Eventually.of_forall fun _ ↦ le_top
  -- Each of the three terms of the bound of one row is made at most `δ / 3`: first the level
  -- `max c 0` for `Vₙ`, then the truncation level `ε`, and finally the row `n`.
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
  obtain ⟨c, hc⟩ := hV (δ / 3) hδ3
  have hd : 0 < (δ / 3).toReal :=
    ENNReal.toReal_pos hδ3.ne' (ENNReal.div_ne_top hδtop (by norm_num))
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧
      ENNReal.ofReal (2 * ε ^ 2 * max c 0 / (η / 2) ^ 2) ≤ δ / 3 := by
    refine ⟨Real.sqrt ((δ / 3).toReal * η ^ 2 / (8 * (max c 0 + 1))),
      Real.sqrt_pos.2 (by positivity), ENNReal.ofReal_le_of_le_toReal ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    calc 2 * ((δ / 3).toReal * η ^ 2 / (8 * (max c 0 + 1))) * max c 0 / (η / 2) ^ 2
        = (δ / 3).toReal * (max c 0 / (max c 0 + 1)) := by
          field_simp
          ring
      _ ≤ (δ / 3).toReal :=
          mul_le_of_le_one_right hd.le ((div_le_one (by positivity)).2 (by linarith))
  have hH := tendstoInMeasure_iff_norm.1
    ((tendstoInMeasure_sum_indicator_sq hX hL hε).sub (hL ε hε)) (η / 2) (half_pos hη)
  filter_upwards [hc, ENNReal.tendsto_nhds_zero.1 hH (δ / 3) hδ3] with n hn hHn
  calc _ = μ {ω | η ≤ |∑ j ∈ range (k n), X n j ω ^ 2 -
        ∑ j ∈ range (k n), μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω|} := by
        simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    _ ≤ _ := measure_le_abs_sum_sq_sub_le hXm hX n ε (max c 0) hη
    _ ≤ δ / 3 + δ / 3 + δ / 3 := by
        gcongr
        · exact (measure_mono fun ω hω ↦ (le_max_left c 0).trans_lt hω).trans hn
        · refine (measure_mono fun ω hω ↦ ?_).trans hHn
          simpa only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] using hω
    _ = δ := ENNReal.add_thirds δ

end Array

end MeasureTheory

end TauCeti
