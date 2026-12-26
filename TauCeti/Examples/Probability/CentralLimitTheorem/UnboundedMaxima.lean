/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.CentralLimitTheorem.McLeish
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Distributions.Bernoulli.Uniform

/-!
# Rare spikes: the `L²` bound on the row maxima in McLeish's theorem is needed

McLeish's central limit theorem,
`TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_sum_sq`, asks of a
martingale difference array that its row maxima `maxⱼ |X n j|` be bounded in `L²` and tend to `0`
in probability, and that its row sums of squares `∑ⱼ (X n j) ^ 2` tend in probability to a constant
`σ²`. Then the row sums converge in law to `N(0, σ²)`. This file shows that the `L²` bound cannot
be dropped: without it, mass can escape through rare large entries, and the limit law can be a
Gaussian law which is not centred.

Row `n` has `2 n` independent entries. The first `n` are signs scaled by `1/√n`. The last `n` are
centred spikes `n (1{A} - 1/n²)` for events `A` of probability `1/n²`: such an entry equals
`n - 1/n` with probability `1/n²` and `-1/n` otherwise. To put all rows on one probability space,
they are driven by one independent sequence `U 0, U 1, …` of real variables, with `U 1, U 2, …`
uniform on `[0, 1]`, entry `j` being a function of `U (j + 1)`, and every row carries the natural
filtration of `U`. Outside an event of probability at most `1/n` no spike of row `n` occurs. There
the row maximum is `1/√n`, the sum of squares is `1 + 1/n`, and the last `n` entries sum to `-1`.
Hence

* the row maxima tend to `0` in probability and the row sums of squares tend to `1`;
* the row sums converge in law to `N(-1, 1)`, so to no centred Gaussian law;
* the second moments of the row maxima tend to infinity, since a spike occurs in row `n` with
  probability at least `1/(n + 1)`.

## Main results

* `TauCeti.Examples.UnboundedMaxima.spikeArray`: the array of scaled signs followed by spikes.
* `TauCeti.Examples.UnboundedMaxima.isMartingaleDiffArray_spikeArray`: it is a martingale
  difference array.
* `TauCeti.Examples.UnboundedMaxima.tendstoInMeasure_sup_nnNorm_spikeArray`: its row maxima tend
  to `0` in probability.
* `TauCeti.Examples.UnboundedMaxima.tendstoInMeasure_sum_sq_spikeArray`: its row sums of squares
  tend to `1` in probability.
* `TauCeti.Examples.UnboundedMaxima.tendsto_lintegral_sup_nnNorm_sq_spikeArray`: the second moments
  of its row maxima tend to `∞`.
* `TauCeti.Examples.UnboundedMaxima.tendstoInDistribution_sum_spikeArray`: its row sums converge in
  law to `N(-1, 1)`.
* `TauCeti.Examples.UnboundedMaxima.exists_isMartingaleDiffArray_not_tendstoInDistribution`: the
  `L²` bound on the row maxima cannot be dropped from McLeish's theorem.

## References

* D. L. McLeish, *Dependent central limit theorems and invariance principles*, Ann. Probab. 2
  (1974), 620–628.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti.MeasureTheory
open scoped NNReal ENNReal Topology unitInterval

namespace TauCeti.Examples.UnboundedMaxima

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {U : ℕ → Ω → ℝ}

/-! ### The array -/

/-- The spike array driven by a sequence `U`. For `j < n`, entry `j` of row `n` is the sign
`±1/√n`, positive when `U (j + 1) < 1/2`; for `j ≥ n` it is the centred spike
`n (1{U (j + 1) < 1/n²} - 1/n²)`. It is used with row lengths `2 n`. -/
def spikeArray (U : ℕ → Ω → ℝ) (n j : ℕ) (ω : Ω) : ℝ :=
  if j < n then (√n)⁻¹ * (if U (j + 1) ω < 1 / 2 then 1 else -1)
  else n * ((Set.Iio ((n : ℝ) ^ 2)⁻¹).indicator 1 (U (j + 1) ω) - ((n : ℝ) ^ 2)⁻¹)

/-- The entries of the first half of a row are signs scaled by `1/√n`. -/
theorem spikeArray_of_lt (U : ℕ → Ω → ℝ) {n j : ℕ} (hj : j < n) (ω : Ω) :
    spikeArray U n j ω = (√n)⁻¹ * (if U (j + 1) ω < 1 / 2 then 1 else -1) :=
  ite_eq_left hj

/-- The entries of the second half of a row are centred spikes of height `n`. -/
theorem spikeArray_of_le (U : ℕ → Ω → ℝ) {n j : ℕ} (hj : n ≤ j) (ω : Ω) :
    spikeArray U n j ω =
      n * ((Set.Iio ((n : ℝ) ^ 2)⁻¹).indicator 1 (U (j + 1) ω) - ((n : ℝ) ^ 2)⁻¹) :=
  ite_eq_right hj.not_gt

/-- The function of `U (j + 1)` which entry `j` of row `n` is: two values, separated by a
threshold. -/
private def entry (n j : ℕ) (x : ℝ) : ℝ :=
  if j < n then if x < 1 / 2 then (√n)⁻¹ else -(√n)⁻¹
  else if x < ((n : ℝ) ^ 2)⁻¹ then n - (n : ℝ)⁻¹ else -(n : ℝ)⁻¹

private lemma entry_of_lt {n j : ℕ} (hj : j < n) :
    entry n j = fun x ↦ if x < 1 / 2 then (√n)⁻¹ else -(√n)⁻¹ :=
  funext fun _ ↦ ite_eq_left hj

private lemma entry_of_le {n j : ℕ} (hj : n ≤ j) :
    entry n j = fun x ↦ if x < ((n : ℝ) ^ 2)⁻¹ then n - (n : ℝ)⁻¹ else -(n : ℝ)⁻¹ :=
  funext fun _ ↦ ite_eq_right hj.not_gt

private lemma mul_inv_sq (n : ℕ) : (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ = (n : ℝ)⁻¹ := by
  rcases eq_or_ne (n : ℝ) 0 with hn | hn
  · simp [hn]
  · field_simp

private lemma spikeArray_eq_entry (n j : ℕ) (ω : Ω) :
    spikeArray U n j ω = entry n j (U (j + 1) ω) := by
  rcases lt_or_ge j n with hj | hj
  · rw [spikeArray_of_lt U hj, entry_of_lt hj]
    dsimp only
    split_ifs <;> ring
  · rw [spikeArray_of_le U hj, entry_of_le hj]
    dsimp only
    split_ifs with h <;> simp [h, mul_sub, mul_inv_sq]

private lemma measurable_entry (n j : ℕ) : Measurable (entry n j) := by
  unfold entry
  split_ifs
  · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · exact Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma inv_sq_mem (n : ℕ) : ((n : ℝ) ^ 2)⁻¹ ∈ I :=
  ⟨by positivity, mod_cast Nat.cast_inv_le_one (n ^ 2)⟩

/-- For `j < n`, entry `j` of row `n` takes the values `±1/√n` with probability `1/2` each. -/
theorem hasLaw_spikeArray_of_lt {n j : ℕ} (hj : j < n)
    (hlaw : HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) :
    HasLaw (spikeArray U n j)
      Ber((√n)⁻¹, -(√n)⁻¹, ⟨1 / 2, by norm_num, by norm_num⟩) μ := by
  have h : HasLaw (entry n j) Ber((√n)⁻¹, -(√n)⁻¹, ⟨1 / 2, by norm_num, by norm_num⟩)
      (volume.restrict (Set.Icc 0 1)) := by
    refine ⟨(measurable_entry n j).aemeasurable, ?_⟩
    rw [entry_of_lt hj]
    exact map_volume_restrict_Icc_ite_lt_eq_bernoulliMeasure _ _ ⟨1 / 2, by norm_num, by norm_num⟩
  exact (h.comp hlaw).congr (.of_forall fun ω ↦ spikeArray_eq_entry n j ω)

/-- For `j ≥ n`, entry `j` of row `n` takes the value `n - 1/n` with probability `1/n²` and `-1/n`
otherwise. -/
theorem hasLaw_spikeArray_of_le {n j : ℕ} (hj : n ≤ j)
    (hlaw : HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) :
    HasLaw (spikeArray U n j) Ber(n - (n : ℝ)⁻¹, -(n : ℝ)⁻¹, ⟨((n : ℝ) ^ (2 : ℕ))⁻¹,
      by positivity, mod_cast Nat.cast_inv_le_one (n ^ 2)⟩) μ := by
  have h : HasLaw (entry n j) Ber(n - (n : ℝ)⁻¹, -(n : ℝ)⁻¹, ⟨((n : ℝ) ^ 2)⁻¹, inv_sq_mem n⟩)
      (volume.restrict (Set.Icc 0 1)) := by
    refine ⟨(measurable_entry n j).aemeasurable, ?_⟩
    rw [entry_of_le hj]
    exact map_volume_restrict_Icc_ite_lt_eq_bernoulliMeasure _ _ ⟨((n : ℝ) ^ 2)⁻¹, inv_sq_mem n⟩
  exact (h.comp hlaw).congr (.of_forall fun ω ↦ spikeArray_eq_entry n j ω)

/-- When the sequence `U` is independent, the entries of each row of the spike array are
independent. -/
theorem iIndepFun_spikeArray (hind : iIndepFun U μ) (n : ℕ) : iIndepFun (spikeArray U n) μ := by
  have h : spikeArray U n = fun j ↦ entry n j ∘ U (j + 1) :=
    funext₂ fun j ω ↦ spikeArray_eq_entry n j ω
  rw [h]
  exact (hind.precomp Nat.succ_injective).comp (entry n) (measurable_entry n)

/-- The entries of the spike array are square integrable, indeed in every `Lᵖ`, on a finite
measure space. -/
theorem memLp_spikeArray [IsFiniteMeasure μ] {n j : ℕ} (hU : AEMeasurable (U (j + 1)) μ)
    (p : ℝ≥0∞) : MemLp (spikeArray U n j) p μ := by
  have hm : AEMeasurable (spikeArray U n j) μ :=
    ((measurable_entry n j).comp_aemeasurable hU).congr
      (.of_forall fun ω ↦ (spikeArray_eq_entry n j ω).symm)
  refine MemLp.of_bound hm.aestronglyMeasurable
    (max |(√n)⁻¹| (max |n - (n : ℝ)⁻¹| |(n : ℝ)⁻¹|)) (.of_forall fun ω ↦ ?_)
  rw [spikeArray_eq_entry, entry, Real.norm_eq_abs]
  split_ifs <;> simp

private lemma integral_spikeArray {n j : ℕ}
    (hlaw : HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) :
    ∫ ω, spikeArray U n j ω ∂μ = 0 := by
  rcases lt_or_ge j n with hj | hj
  · rw [(hasLaw_spikeArray_of_lt hj hlaw).integral_eq, integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    ring
  · rw [(hasLaw_spikeArray_of_le hj hlaw).integral_eq, integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    rw [← mul_inv_sq n]
    ring

/-- **The spike array is a martingale difference array** for the natural filtration of an
independent sequence `U` whose terms `U (j + 1)` are uniform on `[0, 1]`, in every row. The law of
`U 0` does not matter: it only enters the filtration. -/
theorem isMartingaleDiffArray_spikeArray (hUm : ∀ j, StronglyMeasurable (U j))
    (hind : iIndepFun U μ) (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) :
    IsMartingaleDiffArray μ (fun _ ↦ Filtration.natural U hUm) (fun n ↦ 2 * n)
      (spikeArray U) := by
  have := hind.isProbabilityMeasure
  have h : spikeArray U = fun n j ω ↦ entry n j (U (j + 1) ω) :=
    funext₂ fun n j ↦ funext (spikeArray_eq_entry n j)
  rw [h]
  refine isMartingaleDiffArray_comp_succ_of_iIndepFun hUm hind
    (fun n j _ ↦ measurable_entry n j) (fun n j _ ↦ ?_) fun n j _ ↦ ?_
  · exact (memLp_one_iff_integrable.1 (memLp_spikeArray (hlaw j).aemeasurable 1)).congr
      (.of_forall fun ω ↦ spikeArray_eq_entry n j ω)
  · simpa only [spikeArray_eq_entry] using integral_spikeArray (n := n) (hlaw j)

/-! ### The event that a spike occurs -/

/-- The event that one of the spikes of row `n` occurs. -/
private def spikeSet (U : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  ⋃ j ∈ range n, U (n + j + 1) ⁻¹' Set.Iio ((n : ℝ) ^ 2)⁻¹

/-- Off the event that a spike occurs, every entry of the second half of row `n` is `-1/n`. -/
private lemma spikeArray_add_of_notMem {n j : ℕ} (hj : j < n) {ω : Ω} (hω : ω ∉ spikeSet U n) :
    spikeArray U n (n + j) ω = -(n : ℝ)⁻¹ := by
  have h : ¬ U (n + j + 1) ω < ((n : ℝ) ^ 2)⁻¹ := fun h ↦
    hω (Set.mem_biUnion (mem_coe.2 (mem_range.2 hj)) h)
  rw [spikeArray_eq_entry, entry_of_le (n.le_add_right j)]
  exact ite_eq_right h

private lemma measure_preimage_Iio {j : ℕ}
    (hlaw : HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) (n : ℕ) :
    μ (U (j + 1) ⁻¹' Set.Iio ((n : ℝ) ^ 2)⁻¹) = ENNReal.ofReal ((n : ℝ) ^ 2)⁻¹ := by
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio, hlaw.map_eq,
    Measure.restrict_apply measurableSet_Iio]
  have h : Set.Iio ((n : ℝ) ^ 2)⁻¹ ∩ Set.Icc 0 1 = Set.Ico 0 ((n : ℝ) ^ 2)⁻¹ := by
    ext x
    have := (inv_sq_mem n).2
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor <;> intro hx <;> refine ⟨?_, ?_⟩ <;> try constructor
    all_goals linarith [hx.1, hx.2]
  rw [h, Real.volume_Ico, sub_zero]

/-- A spike occurs in row `n` with probability at most `1/n`. -/
private lemma measure_spikeSet_le
    (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) (n : ℕ) :
    μ (spikeSet U n) ≤ ENNReal.ofReal (n : ℝ)⁻¹ := by
  refine (measure_biUnion_finset_le _ _).trans_eq ?_
  simp only [measure_preimage_Iio (hlaw _), sum_const, card_range, nsmul_eq_mul]
  rw [← mul_inv_sq, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast]

private lemma nullMeasurableSet_spikeSet
    (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) (n : ℕ) :
    NullMeasurableSet (spikeSet U n) μ :=
  .biUnion (range n).countable_toSet fun j _ ↦
    (hlaw (n + j)).aemeasurable.nullMeasurableSet_preimage measurableSet_Iio

/-- By Bernoulli's inequality, `(1 - 1/n²) ^ n (1 + 1/n) ≤ (1 - 1/n⁴) ^ n ≤ 1`. -/
private lemma one_sub_inv_sq_pow_le {n : ℕ} (hn : n ≠ 0) :
    (1 - ((n : ℝ) ^ 2)⁻¹) ^ n ≤ n / (n + 1) := by
  have hp := inv_sq_mem n
  have hmul := mul_inv_sq n
  set p : ℝ := ((n : ℝ) ^ 2)⁻¹
  have hle : (1 - p) ^ n * (1 + n * p) ≤ 1 := by
    calc (1 - p) ^ n * (1 + n * p) ≤ (1 - p) ^ n * (1 + p) ^ n :=
          mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith [hp.1]) n)
            (pow_nonneg (by linarith [hp.2]) n)
      _ = (1 - p ^ 2) ^ n := by rw [← mul_pow]; ring
      _ ≤ 1 := pow_le_one₀ (by nlinarith [hp.1, hp.2]) (by nlinarith [hp.1])
  rw [hmul] at hle
  rw [le_div_iff₀ (by positivity)]
  calc (1 - p) ^ n * (n + 1) = (1 - p) ^ n * (1 + (n : ℝ)⁻¹) * n := by field_simp
    _ ≤ 1 * n := mul_le_mul_of_nonneg_right hle n.cast_nonneg
    _ = n := one_mul _

/-- For independent `U`, a spike occurs in row `n ≥ 1` with probability at least `1/(n + 1)`. -/
private lemma le_measure_spikeSet (hind : iIndepFun U μ)
    (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) {n : ℕ} (hn : n ≠ 0) :
    ENNReal.ofReal ((n : ℝ) + 1)⁻¹ ≤ μ (spikeSet U n) := by
  have := hind.isProbabilityMeasure
  set p : ℝ := ((n : ℝ) ^ 2)⁻¹
  have hp : p ∈ I := inv_sq_mem n
  have hnull (j : ℕ) : NullMeasurableSet (U (j + 1) ⁻¹' Set.Iio p) μ :=
    (hlaw j).aemeasurable.nullMeasurableSet_preimage measurableSet_Iio
  have hreal (j : ℕ) : μ.real (U (j + 1) ⁻¹' Set.Iio p) = p := by
    rw [measureReal_def, measure_preimage_Iio (hlaw j), ENNReal.toReal_ofReal hp.1]
  -- By independence, no spike occurs with probability `(1 - p) ^ n`.
  have hcompl : μ.real (spikeSet U n)ᶜ = (1 - p) ^ n := by
    have h := (hind.precomp (g := fun j ↦ n + j + 1) fun a b hab ↦ by simpa using hab
      ).measure_inter_preimage_eq_mul (range n) (sets := fun _ ↦ (Set.Iio p)ᶜ)
        fun _ _ ↦ measurableSet_Iio.compl
    have hset : (spikeSet U n)ᶜ = ⋂ j ∈ range n, U (n + j + 1) ⁻¹' (Set.Iio p)ᶜ := by
      simp only [spikeSet, Set.compl_iUnion, Set.preimage_compl, p]
    rw [hset, measureReal_def]
    refine (congrArg ENNReal.toReal h).trans ?_
    rw [ENNReal.toReal_prod, prod_congr rfl fun j _ ↦ ?_, prod_const, card_range]
    rw [← measureReal_def, Set.preimage_compl, probReal_compl_eq_one_sub₀ (hnull _), hreal]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have h2 : μ.real (spikeSet U n) = 1 - (1 - p) ^ n := by
    rw [← hcompl, probReal_compl_eq_one_sub₀ (nullMeasurableSet_spikeSet hlaw n)]
    ring
  rw [← measureReal_def, h2]
  have h1 : (1 - p) ^ n ≤ n / (n + 1) := one_sub_inv_sq_pow_le hn
  have h3 : ((n : ℝ) + 1)⁻¹ = 1 - n / (n + 1) := by field_simp; ring
  linarith

/-- A sequence of functions which off the rare event of a spike are constants `c n → a` tends to
`a` in probability. -/
private lemma tendstoInMeasure_of_eq_of_notMem
    (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) {f : ℕ → Ω → ℝ}
    {c : ℕ → ℝ} {a : ℝ} (hc : Tendsto c atTop (𝓝 a))
    (h : ∀ n ≠ 0, ∀ ω ∉ spikeSet U n, f n ω = c n) :
    TendstoInMeasure μ f atTop fun _ ↦ a := by
  refine hc.tendstoInMeasure_const.congr_of_tendsto_measure_ne ?_
  have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_spikeSet_le hlaw n)
  by_contra hS
  exact hω (h n hn ω hS).symm

/-! ### Row maxima and sums of squares -/

private lemma abs_spikeArray_of_lt {n j : ℕ} (hj : j < n) (ω : Ω) :
    |spikeArray U n j ω| = (√n)⁻¹ := by
  rw [spikeArray_of_lt U hj]
  split_ifs <;> simp [abs_of_nonneg]

/-- **The row maxima of the spike array tend to `0` in probability.** Off an event of probability
at most `1/n`, the maximum of row `n` is `1/√n`. -/
theorem tendstoInMeasure_sup_nnNorm_spikeArray
    (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) :
    TendstoInMeasure μ
      (fun n ω ↦ (((range (2 * n)).sup fun j ↦ ‖spikeArray U n j ω‖₊ : ℝ≥0) : ℝ)) atTop 0 := by
  have hc : Tendsto (fun n : ℕ ↦ (√n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendstoInMeasure_of_eq_of_notMem hlaw hc fun n hn ω hω ↦ le_antisymm ?_ ?_
  · rw [← Real.coe_toNNReal (√n)⁻¹ (by positivity), NNReal.coe_le_coe]
    refine Finset.sup_le fun j hj ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
    rcases lt_or_ge j n with hjn | hjn
    · exact (abs_spikeArray_of_lt hjn ω).le
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjn
      rw [spikeArray_add_of_notMem (by rw [mem_range] at hj; lia) hω, abs_neg,
        abs_of_nonneg (by positivity)]
      have h1 : (1 : ℝ) ≤ n := mod_cast Nat.one_le_iff_ne_zero.2 hn
      exact inv_anti₀ (by positivity) (Real.sqrt_le_self_iff.2 (.inr h1))
  · rw [← abs_spikeArray_of_lt (U := U) (Nat.pos_of_ne_zero hn) ω, ← Real.norm_eq_abs,
      ← coe_nnNorm, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun j ↦ ‖spikeArray U n j ω‖₊) (mem_range.2 (by lia))

/-- **The row sums of squares of the spike array tend to `1` in probability.** Off an event of
probability at most `1/n`, the sum of squares of row `n` is `1 + 1/n`. -/
theorem tendstoInMeasure_sum_sq_spikeArray
    (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) :
    TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (2 * n), spikeArray U n j ω ^ 2) atTop
      fun _ ↦ 1 := by
  have hc : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  refine tendstoInMeasure_of_eq_of_notMem hlaw hc fun n hn ω hω ↦ ?_
  have h1 : ∑ j ∈ range n, spikeArray U n j ω ^ 2 = 1 := by
    rw [sum_congr rfl fun j hj ↦ by
      rw [← sq_abs, abs_spikeArray_of_lt (mem_range.1 hj), inv_pow, Real.sq_sqrt n.cast_nonneg]]
    simp [hn]
  have h2 : ∑ j ∈ range n, spikeArray U n (n + j) ω ^ 2 = (n : ℝ)⁻¹ := by
    rw [sum_congr rfl fun j hj ↦ by rw [spikeArray_add_of_notMem (mem_range.1 hj) hω]]
    simp [mul_inv_sq]
  rw [two_mul, sum_range_add, h1, h2]

/-- **The second moments of the row maxima of the spike array tend to infinity**, so the row maxima
are not bounded in `L²`: with probability at least `1/(n + 1)`, the maximum of row `n` is at least
`n - 1/n`. -/
theorem tendsto_lintegral_sup_nnNorm_sq_spikeArray (hind : iIndepFun U μ)
    (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) :
    Tendsto (fun n ↦ ∫⁻ ω,
      (((range (2 * n)).sup fun j ↦ ‖spikeArray U n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ) atTop (𝓝 ∞) := by
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) - 3)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp
      (tendsto_atTop_add_const_right _ (-3) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (.of_forall fun _ ↦ le_top)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h1 : (1 : ℝ) ≤ n := mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  calc ENNReal.ofReal ((n : ℝ) - 3)
      ≤ ENNReal.ofReal ((n - (n : ℝ)⁻¹) ^ 2 * ((n : ℝ) + 1)⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
    _ ≤ ENNReal.ofReal (n - (n : ℝ)⁻¹) ^ 2 * μ (spikeSet U n) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by linarith)]
        gcongr
        exact le_measure_spikeSet hind hlaw hn
    _ = ∫⁻ ω, (spikeSet U n).indicator (fun _ ↦ ENNReal.ofReal (n - (n : ℝ)⁻¹) ^ 2) ω ∂μ :=
        (lintegral_indicator_const₀ (nullMeasurableSet_spikeSet hlaw n) _).symm
    _ ≤ _ := lintegral_mono fun ω ↦ ?_
  refine Set.indicator_apply_le' (fun hω ↦ ?_) fun _ ↦ zero_le
  obtain ⟨j, hj, hω⟩ := Set.mem_iUnion₂.1 hω
  have hX : spikeArray U n (n + j) ω = n - (n : ℝ)⁻¹ := by
    rw [spikeArray_eq_entry, entry_of_le (n.le_add_right j)]
    exact ite_eq_left hω
  gcongr
  rw [← hX]
  refine (Real.ofReal_le_eNorm _).trans (ENNReal.coe_le_coe.2 ?_)
  exact Finset.le_sup (f := fun j ↦ ‖spikeArray U n j ω‖₊)
    (mem_range.2 (by rw [mem_range] at hj; lia))

/-! ### Row sums -/

section RowSums

variable (hind : iIndepFun U μ)
  (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ)

include hind hlaw

/-- **The central limit theorem for the first halves of the rows**, whose sums are normalized sums
of independent signs. -/
private lemma tendstoInDistribution_sum_first {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) μ') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ range n, spikeArray U n j ω) atTop Y
      (fun _ ↦ μ) μ' := by
  set s : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 1 else -1
  have hs : Measurable s := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hslaw (j : ℕ) : HasLaw (s ∘ U (j + 1)) Ber(1, -1, ⟨1 / 2, by norm_num, by norm_num⟩) μ :=
    HasLaw.comp ⟨hs.aemeasurable, map_volume_restrict_Icc_ite_lt_eq_bernoulliMeasure _ _
      ⟨1 / 2, by norm_num, by norm_num⟩⟩ (hlaw j)
  have h := tendstoInDistribution_inv_sqrt_mul_sum (X := fun j ↦ s ∘ U (j + 1)) hY
    (by rw [(hslaw 0).integral_eq, integral_bernoulliMeasure]; norm_num)
    (by
      have h2 : (s ∘ U (0 + 1)) ^ 2 = 1 := by
        ext ω
        simp only [Pi.pow_apply, Function.comp_apply, s, Pi.one_apply]
        split_ifs <;> norm_num
      rw [h2]
      simp)
    ((hind.precomp Nat.succ_injective).comp (fun _ ↦ s) fun _ ↦ hs)
    fun j ↦ (hslaw j).identDistrib (hslaw 0)
  refine h.congr (fun n ↦ .of_forall fun ω ↦ ?_) .rfl
  simp only [Function.comp_apply, mul_sum]
  exact sum_congr rfl fun j hj ↦ (spikeArray_of_lt U (mem_range.1 hj) ω).symm

/-- **The row sums of the spike array converge in law to `N(-1, 1)`.** The first half of row `n`
is asymptotically standard normal, and off an event of probability at most `1/n` the second half
sums to `-1`. -/
theorem tendstoInDistribution_sum_spikeArray [IsProbabilityMeasure μ] {Ω' : Type*}
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal (-1) 1) μ') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ range (2 * n), spikeArray U n j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  have hY : HasLaw (fun ω ↦ Z ω + 1) (gaussianReal 0 1) μ' := by
    simpa using gaussianReal_add_const hZ 1
  have hsecond : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range n, spikeArray U n (n + j) ω) atTop
      fun _ ↦ -1 := by
    refine tendstoInMeasure_of_eq_of_notMem hlaw tendsto_const_nhds fun n hn ω hω ↦ ?_
    rw [sum_congr rfl fun j hj ↦ spikeArray_add_of_notMem (mem_range.1 hj) hω]
    simp [hn]
  have h := (tendstoInDistribution_sum_first hind hlaw hY).add_of_tendstoInMeasure_const hsecond
    fun n ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
      (memLp_spikeArray (hlaw (n + j)).aemeasurable 1).aestronglyMeasurable.aemeasurable
  refine h.congr (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ by simp)
  simp only [Pi.add_apply, two_mul, sum_range_add]

/-- **The row sums of the spike array converge in law to no centred Gaussian law** `N(0, v)`,
degenerate or not: their limit law `N(-1, 1)` has mean `-1`. -/
theorem not_tendstoInDistribution_sum_spikeArray [IsProbabilityMeasure μ] (v : ℝ≥0)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 v) μ') :
    ¬ TendstoInDistribution (fun n ω ↦ ∑ j ∈ range (2 * n), spikeArray U n j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  intro h
  have hlimit := tendstoInDistribution_unique _ h
    (tendstoInDistribution_sum_spikeArray hind hlaw (HasLaw.id (μ := gaussianReal (-1) 1)))
  rw [hZ.map_eq, Measure.map_id, gaussianReal_ext_iff] at hlimit
  norm_num at hlimit

end RowSums

/-- **The `L²` bound on the row maxima cannot be dropped from McLeish's theorem.** There is a
martingale difference array `X` of square-integrable entries, with row lengths `2 n` and one
filtration for all rows, whose row maxima tend to `0` in probability and whose row sums of squares
tend to `1` in probability, while its row sums converge in law to `N(-1, 1)`, hence to no centred
Gaussian law. The second moments of its row maxima tend to infinity. -/
theorem exists_isMartingaleDiffArray_not_tendstoInDistribution :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m) (X : ℕ → ℕ → Ω → ℝ),
      IsMartingaleDiffArray μ (fun _ ↦ ℱ) (fun n ↦ 2 * n) X ∧ (∀ n j, MemLp (X n j) 2 μ) ∧
      TendstoInMeasure μ
        (fun n ω ↦ (((range (2 * n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ)) atTop 0 ∧
      TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (2 * n), X n j ω ^ 2) atTop (fun _ ↦ 1) ∧
      Tendsto (fun n ↦ ∫⁻ ω,
        (((range (2 * n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ) atTop (𝓝 ∞) ∧
      TendstoInDistribution (fun n ω ↦ ∑ j ∈ range (2 * n), X n j ω) atTop id (fun _ ↦ μ)
        (gaussianReal (-1) 1) ∧
      ∀ (v : ℝ≥0) {Ω' : Type} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
        {Z : Ω' → ℝ}, HasLaw Z (gaussianReal 0 v) μ' →
        ¬ TendstoInDistribution (fun n ω ↦ ∑ j ∈ range (2 * n), X n j ω) atTop Z
          (fun _ ↦ μ) μ' := by
  set μ : Measure (ℕ → I) := Measure.infinitePi fun _ ↦ volume
  set U : ℕ → (ℕ → I) → ℝ := fun j ω ↦ ω j
  have hUm (j : ℕ) : StronglyMeasurable (U j) :=
    (measurable_subtypeVal.comp (measurable_pi_apply j)).stronglyMeasurable
  have hind : iIndepFun U μ := iIndepFun_infinitePi fun _ ↦ measurable_subtypeVal
  have hlaw (j : ℕ) : HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ :=
    (unitInterval.measurePreserving_subtypeVal.comp
      (measurePreserving_eval_infinitePi _ (j + 1))).hasLaw
  exact ⟨ℕ → I, inferInstance, μ, inferInstance, Filtration.natural U hUm, spikeArray U,
    isMartingaleDiffArray_spikeArray hUm hind hlaw,
    fun _ _ ↦ memLp_spikeArray (hlaw _).aemeasurable 2,
    tendstoInMeasure_sup_nnNorm_spikeArray hlaw, tendstoInMeasure_sum_sq_spikeArray hlaw,
    tendsto_lintegral_sup_nnNorm_sq_spikeArray hind hlaw,
    tendstoInDistribution_sum_spikeArray hind hlaw HasLaw.id,
    fun v _ _ _ _ _ hZ ↦ not_tendstoInDistribution_sum_spikeArray hind hlaw v hZ⟩

end TauCeti.Examples.UnboundedMaxima
