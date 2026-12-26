/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CentralLimitTheorem.McLeish
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Martingale.Difference.SumSq
import TauCeti.Probability.Martingale.Dvoretzky
import TauCeti.Probability.Process.Stopping.Basic

/-!
# The martingale central limit theorem with conditional variances

Let `X` be a martingale difference array of square-integrable entries on a probability space
`(Ω, μ)`: row `n` has the entries `X n j`, `j < k n`, each measurable for the next σ-algebra of the
row filtration `ℱ n` and conditionally centred given the current one. If the sums of the
conditional variances `∑ⱼ E[(X n j) ^ 2 | ℱ n j]` tend in probability to a constant `σ² ≥ 0`, and
for every `ε > 0` the conditional Lindeberg sums `∑ⱼ E[(X n j) ^ 2 1{|X n j| > ε} | ℱ n j]` tend to
`0` in probability, then the row sums `∑ⱼ X n j` converge in law to the centred Gaussian law
`N(0, σ²)` (`TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_condVar`).
The filtrations of different rows need not be related, and `σ² = 0` is allowed, the limit being
then the Dirac mass at `0`. This is the array form of Brown's martingale central limit theorem,
the martingale form of the Lindeberg–Feller theorem: for independent rows with their natural
filtrations the conditional sums are the unconditional ones.

Its form for a single sequence `X 0, X 1, …` of square-integrable martingale differences for a
filtration `ℱ` is the central limit theorem normalized by `√n`
(`TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_of_condVar`): if the averages
`n⁻¹ ∑_{j < n} E[(X j) ^ 2 | ℱ j]` of the conditional variances tend in probability to `σ²`, and
for every `ε > 0` the Lindeberg averages `n⁻¹ ∑_{j < n} E[(X j) ^ 2 1{|X j| > ε √n}]` tend to `0`,
then `n^{-1/2} ∑_{j < n} X j` converges in law to `N(0, σ²)`. It is the theorem for the array
`X j / √n`, `j < n`, whose conditional Lindeberg sums tend to `0` in `L¹`. For martingale
differences bounded by a common constant the Lindeberg condition holds automatically
(`TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_of_condVar_of_abs_le`).

## Implementation notes

The theorem is derived from McLeish's central limit theorem
(`TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_sum_sq`), stated with
the sums of squares in place of the conditional variances.

* Each row is stopped before the partial sums of its conditional variances exceed `σ² + 1`: entry
  `j` is kept on the event `{∑_{i ≤ j} E[(X n i) ^ 2 | ℱ n i] ≤ σ² + 1}`, which lies in `ℱ n j`.
  The stopped array is again a martingale difference array, and it agrees with `X` outside the
  event that the conditional variance sum of the row exceeds `σ² + 1`, whose probability tends
  to `0`.
* The second moment of a kept entry is the integral of its conditional variance over the event
  that keeps it, so the squared row maxima of the stopped array have integrals at most `σ² + 1`.
* The row maxima of `X` tend to `0` in probability by Dvoretzky's inequality
  (`TauCeti.MeasureTheory.tendstoInMeasure_sup_nnnorm_of_condExp_lindeberg`), and its sums of
  squares tend to `σ²` because they are asymptotically equivalent to the conditional variance
  sums (`TauCeti.MeasureTheory.tendstoInMeasure_sum_sq_sub_sum_condExp_sq`). Both statements pass
  to the stopped array, which differs from `X` only on events of vanishing probability.
* McLeish's theorem gives the limit law of the stopped row sums, and Slutsky's lemma
  (`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`) that of the original ones.

## Main results

* `TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_condVar`: the
  martingale central limit theorem with conditional variances.
* `TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_of_condVar`: its form for a single
  martingale difference sequence normalized by `√n`.
* `TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_of_condVar_of_abs_le`: the same
  for uniformly bounded martingale differences, with no Lindeberg hypothesis.

## References

* B. M. Brown, *Martingale central limit theorems*, Ann. Math. Statist. 42 (1971), 59–66.
* P. Hall and C. C. Heyde, *Martingale Limit Theory and Its Application*, Academic Press, 1980,
  §3.2.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, §8.2 (Theorem 8.2.4 and its
  proof, Theorem 8.2.8).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace TauCeti

namespace MeasureTheory

namespace IsMartingaleDiffArray

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : ℕ → Filtration ℕ m₀}
  {k : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ}

/-! ### Stopping a row before its conditional variances exceed a level -/

/-- Entry `j` of row `n` of `X`, kept while the partial sum `∑_{i ≤ j} E[(X n i) ^ 2 | ℱ n i]` of
the conditional variances is at most `c`, and replaced by `0` afterwards. -/
private noncomputable def stopCondVar (μ : Measure Ω) (ℱ : ℕ → Filtration ℕ m₀)
    (X : ℕ → ℕ → Ω → ℝ) (c : ℝ) (n j : ℕ) : Ω → ℝ :=
  {ω | ∑ i ∈ range (j + 1), μ[fun ω ↦ X n i ω ^ 2 | ℱ n i] ω ≤ c}.indicator (X n j)

/-- The event that keeps entry `j` of a stopped row lies in `ℱ n j`. -/
private lemma measurableSet_stopCondVar (c : ℝ) (n j : ℕ) :
    MeasurableSet[ℱ n j] {ω | ∑ i ∈ range (j + 1), μ[fun ω ↦ X n i ω ^ 2 | ℱ n i] ω ≤ c} :=
  measurableSet_sum_range_le (fun _ ↦ stronglyMeasurable_condExp) stronglyMeasurable_const

private lemma stopCondVar_isMartingaleDiffArray (hX : IsMartingaleDiffArray μ ℱ k X) (c : ℝ) :
    IsMartingaleDiffArray μ ℱ k (stopCondVar μ ℱ X c) :=
  hX.indicator fun _ _ _ ↦ measurableSet_stopCondVar c _ _

/-- Almost everywhere, the conditional second moments `E[(X n j) ^ 2 | ℱ n j]` of a row are all
nonnegative. -/
private lemma ae_condExp_sq_nonneg (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ j, 0 ≤ μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω :=
  ae_all_iff.2 fun j ↦ condExp_nonneg (.of_forall fun ω ↦ sq_nonneg (X n j ω))

/-- Almost everywhere, the stopped row agrees with row `n` of `X` where the sum of the
conditional variances of the row is at most the level `c`. -/
private lemma ae_stopCondVar_eq (c : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∑ j ∈ range (k n), μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω ≤ c →
      ∀ j < k n, stopCondVar μ ℱ X c n j ω = X n j ω := by
  filter_upwards [ae_condExp_sq_nonneg n] with ω h0 hV j hj
  exact Set.indicator_of_mem ((sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hj)
    fun i _ _ ↦ h0 i).trans hV) _

/-- A function `G n ω` of the entries of row `n` that only depends on the entries `j < k n` takes
the same value on the stopped row as on row `n` of `X`, outside an event whose probability is at
most that of the sum of the conditional variances of the row exceeding the level `c`. If these
probabilities tend to `0`, so do those of the events where the two values differ. -/
private lemma tendsto_measure_ne_stopCondVar {c : ℝ}
    (hc : Tendsto (fun n ↦ μ {ω | c < ∑ j ∈ range (k n), μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω})
      atTop (𝓝 0))
    (G : ℕ → Ω → (ℕ → ℝ) → ℝ)
    (hG : ∀ n ω a b, (∀ j < k n, a j = b j) → G n ω a = G n ω b) :
    Tendsto (fun n ↦ μ {ω | G n ω (fun j ↦ X n j ω) ≠ G n ω (fun j ↦ stopCondVar μ ℱ X c n j ω)})
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ ↦ zero_le) fun n ↦
    measure_mono_ae <| by
      filter_upwards [ae_stopCondVar_eq (μ := μ) (ℱ := ℱ) (X := X) c n] with ω hω hne
      by_contra hle
      exact hne (hG n ω _ _ fun j hj ↦ (hω (not_lt.1 hle) j hj).symm)

/-- The sum of the second moments of the entries of a stopped row is at most the level `c ≥ 0`:
the second moment of a kept entry is the integral of its conditional variance over the event that
keeps it, and the conditional variances of the kept entries add up to at most `c`. -/
private lemma integral_sum_sq_stopCondVar_le [IsProbabilityMeasure μ]
    (hL2 : ∀ n, ∀ j < k n, MemLp (X n j) 2 μ) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    ∫ ω, ∑ j ∈ range (k n), stopCondVar μ ℱ X c n j ω ^ 2 ∂μ ≤ c := by
  set B : ℕ → Set Ω := fun j ↦ {ω | ∑ i ∈ range (j + 1), μ[fun ω ↦ X n i ω ^ 2 | ℱ n i] ω ≤ c}
  have hB (j : ℕ) : MeasurableSet (B j) := (ℱ n).le j _ (measurableSet_stopCondVar c n j)
  have hsq (j : ℕ) : (fun ω ↦ stopCondVar μ ℱ X c n j ω ^ 2) =
      (B j).indicator fun ω ↦ X n j ω ^ 2 := by
    ext ω
    simp only [stopCondVar, Set.indicator_apply]
    split_ifs
    · rfl
    · simp
  have hint (j : ℕ) (hj : j < k n) :
      ∫ ω, stopCondVar μ ℱ X c n j ω ^ 2 ∂μ =
        ∫ ω, (B j).indicator (μ[fun ω ↦ X n j ω ^ 2 | ℱ n j]) ω ∂μ := by
    rw [hsq, integral_indicator (hB j), integral_indicator (hB j),
      setIntegral_condExp ((ℱ n).le j) (hL2 n j hj).integrable_sq
        (measurableSet_stopCondVar c n j)]
  rw [integral_finsetSum _ fun j hj ↦ by
      rw [hsq]; exact (hL2 n j (mem_range.1 hj)).integrable_sq.indicator (hB j),
    sum_congr rfl fun j hj ↦ hint j (mem_range.1 hj),
    ← integral_finsetSum _ fun j _ ↦ integrable_condExp.indicator (hB j)]
  -- The conditional variances of the kept entries add up to at most `c`.
  calc _ ≤ ∫ _ω, c ∂μ := by
        refine integral_mono_ae (integrable_finsetSum _ fun j _ ↦
          integrable_condExp.indicator (hB j)) (integrable_const c) ?_
        filter_upwards [ae_condExp_sq_nonneg (μ := μ) (ℱ := ℱ) (X := X) n] with ω h0
        convert sum_range_ite_sum_le_le h0 hc (k n) using 2 with j
        simp [B, Set.indicator_apply]
    _ = c := by simp

/-- The squared row maxima of the array stopped at a level `c` have integrals at most `c`. -/
private lemma lintegral_sup_sq_stopCondVar_le [IsProbabilityMeasure μ]
    (hL2 : ∀ n, ∀ j < k n, MemLp (X n j) 2 μ) (c : ℝ≥0) (n : ℕ) :
    ∫⁻ ω, (((range (k n)).sup fun j ↦ ‖stopCondVar μ ℱ X c n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ c := by
  have hYL2 (j : ℕ) (hj : j < k n) : MemLp (stopCondVar μ ℱ X c n j) 2 μ :=
    (hL2 n j hj).indicator ((ℱ n).le j _ (measurableSet_stopCondVar c n j)).nullMeasurableSet
  have hint : Integrable (fun ω ↦ ∑ j ∈ range (k n), stopCondVar μ ℱ X c n j ω ^ 2) μ :=
    integrable_finsetSum _ fun j hj ↦ (hYL2 j (mem_range.1 hj)).integrable_sq
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (∑ j ∈ range (k n), stopCondVar μ ℱ X c n j ω ^ 2) ∂μ :=
        lintegral_mono fun ω ↦ ?_
    _ = ENNReal.ofReal (∫ ω, ∑ j ∈ range (k n), stopCondVar μ ℱ X c n j ω ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ by positivity)).symm
    _ ≤ ENNReal.ofReal c :=
        ENNReal.ofReal_le_ofReal (integral_sum_sq_stopCondVar_le hL2 c.coe_nonneg n)
    _ = c := ENNReal.ofReal_coe_nnreal
  -- The squared maximum of the norms of a row is at most the sum of their squares.
  set a : ℕ → ℝ≥0 := fun j ↦ ‖stopCondVar μ ℱ X c n j ω‖₊
  have hsup : ((range (k n)).sup a) ^ 2 ≤ ∑ j ∈ range (k n), a j ^ 2 := by
    rcases (range (k n)).eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨j, hj, hja⟩ := exists_mem_eq_sup _ h a
    rw [hja]
    exact single_le_sum (f := fun j ↦ a j ^ 2) (fun _ _ ↦ zero_le) hj
  have hsum : ENNReal.ofReal (∑ j ∈ range (k n), stopCondVar μ ℱ X c n j ω ^ 2) =
      ((∑ j ∈ range (k n), a j ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp [a]
  rw [hsum, ← ENNReal.coe_pow]
  exact ENNReal.coe_le_coe.2 hsup

/-! ### The martingale central limit theorem with conditional variances -/

/-- **The martingale central limit theorem with conditional variances.** Let `X` be a martingale
difference array of square-integrable entries on a probability space `(Ω, μ)`, with row lengths
`k` and row filtrations `ℱ`. Suppose that the sums of the conditional variances
`∑ⱼ E[(X n j) ^ 2 | ℱ n j]` tend in probability to a constant `σ² ≥ 0`, and that for every
`ε > 0` the conditional Lindeberg sums `∑ⱼ E[(X n j) ^ 2 1{|X n j| > ε} | ℱ n j]` tend to `0` in
probability. Then the row sums `∑ⱼ X n j` converge in law to any random variable `Z` with law
`N(0, σ²)`. The filtrations of different rows need not be related; for `σ² = 0` the limit law is
the Dirac mass at `0`. -/
theorem tendstoInDistribution_sum_of_condVar [IsProbabilityMeasure μ]
    (hX : IsMartingaleDiffArray μ ℱ k X) (hL2 : ∀ n, ∀ j < k n, MemLp (X n j) 2 μ) (σ2 : ℝ≥0)
    (hV : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (k n), μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω)
      atTop (fun _ ↦ (σ2 : ℝ)))
    (hL : ∀ ε : ℝ, 0 < ε → TendstoInMeasure μ (fun n ↦ ∑ j ∈ range (k n),
      μ[{ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) | ℱ n j]) atTop 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) μ') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ range (k n), X n j ω) atTop Z (fun _ ↦ μ) μ' := by
  set c : ℝ≥0 := σ2 + 1
  set Y := stopCondVar μ ℱ X c
  -- The sums of the conditional variances exceed `σ² + 1` with probability tending to `0`.
  have hc : Tendsto (fun n ↦ μ {ω | (c : ℝ) < ∑ j ∈ range (k n),
      μ[fun ω ↦ X n j ω ^ 2 | ℱ n j] ω}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_dist.1 hV 1 one_pos) (fun _ ↦ zero_le) fun n ↦
      measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, c, NNReal.coe_add, NNReal.coe_one, Real.dist_eq] at hω ⊢
    exact (le_abs_self _).trans' (by linarith)
  -- The row maxima of the stopped array tend to `0` in probability.
  have hmax0 : TendstoInMeasure μ
      (fun n ω ↦ (((range (k n)).sup fun j ↦ ‖Y n j ω‖₊ : ℝ≥0) : ℝ)) atTop 0 :=
    (tendstoInMeasure_sup_nnnorm_of_condExp_lindeberg hL2 hL).congr_of_tendsto_measure_ne
      (tendsto_measure_ne_stopCondVar hc
        (fun n _ a ↦ (((range (k n)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ)) fun n _ a b h ↦ by
          rw [Finset.sup_congr rfl fun j hj ↦ by rw [h j (mem_range.1 hj)]])
  -- The sums of squares of `X`, and hence those of the stopped array, tend to `σ²`.
  have hsqX : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (k n), X n j ω ^ 2) atTop
      (fun _ ↦ (σ2 : ℝ)) := by
    have h := (tendstoInMeasure_sum_sq_sub_sum_condExp_sq hX.stronglyMeasurable hL2
      (fun δ hδ ↦ ⟨c, ENNReal.tendsto_nhds_zero.1 hc δ hδ⟩) hL).add hV
    simpa only [sub_add_cancel, Pi.zero_apply, zero_add] using h
  have hsq : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (k n), Y n j ω ^ 2) atTop
      (fun _ ↦ (σ2 : ℝ)) :=
    hsqX.congr_of_tendsto_measure_ne (tendsto_measure_ne_stopCondVar hc
      (fun n _ a ↦ ∑ j ∈ range (k n), a j ^ 2) fun n _ a b h ↦
        sum_congr rfl fun j hj ↦ by rw [h j (mem_range.1 hj)])
  -- McLeish's theorem applies to the stopped array.
  have hYZ := (stopCondVar_isMartingaleDiffArray hX c).tendstoInDistribution_sum_of_sum_sq
    ⟨c, lintegral_sup_sq_stopCondVar_le hL2 c⟩ hmax0 σ2 hsq hZ
  -- The stopped and the original row sums differ only on events of vanishing probability.
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z hYZ
    ((tendstoInMeasure_const 0).congr_of_tendsto_measure_ne ?_) fun n ↦
      (hX.measurable_sum_range n).aemeasurable
  simpa only [sub_self, Pi.sub_apply, Pi.zero_apply] using tendsto_measure_ne_stopCondVar hc
    (fun n ω a ↦ ∑ j ∈ range (k n), X n j ω - ∑ j ∈ range (k n), a j) fun n ω a b h ↦ by
      rw [sum_congr rfl fun j hj ↦ h j (mem_range.1 hj)]

end IsMartingaleDiffArray

/-! ### A single martingale difference sequence normalized by `√n` -/

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- For `n ≠ 0`, the Lindeberg term of `x / √n` at the level `ε` is `n⁻¹` times the Lindeberg term
of `x` at the level `ε √n`. -/
private lemma indicator_inv_sqrt_mul_sq {n : ℕ} (hn : n ≠ 0) (ε : ℝ) (x : Ω → ℝ) :
    ({ω | ε < |(√n)⁻¹ * x ω|}.indicator fun ω ↦ ((√n)⁻¹ * x ω) ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ * {ω | ε * √n < |x ω|}.indicator (fun ω ↦ x ω ^ 2) ω := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  ext ω
  have hiff : ε < |(√n)⁻¹ * x ω| ↔ ε * √n < |x ω| := by
    rw [abs_mul, abs_inv, abs_of_pos hs, inv_mul_eq_div, lt_div_iff₀ hs]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff]
  split_ifs
  · rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  · rw [mul_zero]

/-- **The martingale central limit theorem normalized by `√n`.** Let `X j` be square integrable,
`ℱ (j + 1)`-measurable, with `E[X j | ℱ j] = 0` for every `j`. Suppose that the averages
`n⁻¹ ∑_{j < n} E[(X j) ^ 2 | ℱ j]` of the conditional variances tend in probability to a constant
`σ² ≥ 0`, and that for every `ε > 0` the Lindeberg averages
`n⁻¹ ∑_{j < n} E[(X j) ^ 2 1{|X j| > ε √n}]` tend to `0`. Then `n^{-1/2} ∑_{j < n} X j` converges
in law to any random variable `Z` with law `N(0, σ²)`. For `σ² = 0` the limit law is the Dirac mass
at `0`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_of_condVar [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hadapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hL2 : ∀ j, MemLp (X j) 2 μ)
    (hmds : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (σ2 : ℝ≥0)
    (hV : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n, μ[fun ω ↦ X j ω ^ 2 | ℱ j] ω) atTop
      (fun _ ↦ (σ2 : ℝ)))
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n,
      ∫ ω, {ω | ε * √n < |X j ω|}.indicator (fun ω ↦ X j ω ^ 2) ω ∂μ) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ * ∑ j ∈ range n, X j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  have hY := isMartingaleDiffArray_const_mul hadapt (fun j ↦ (hL2 j).integrable one_le_two) hmds
    (fun n ↦ n) fun n ↦ (√n)⁻¹
  -- The conditional variances of `X j / √n` are those of `X j` divided by `n`.
  have hV' : TendstoInMeasure μ (fun (n : ℕ) ω ↦ ∑ j ∈ range n,
      μ[fun ω ↦ ((√n)⁻¹ * X j ω) ^ 2 | ℱ j] ω) atTop (fun _ ↦ (σ2 : ℝ)) := by
    refine hV.congr_left fun n ↦ ?_
    have hsq (j : ℕ) : (fun ω ↦ ((√n)⁻¹ * X j ω) ^ 2) = (n : ℝ)⁻¹ • fun ω ↦ X j ω ^ 2 := by
      ext ω
      rw [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    filter_upwards [ae_all_iff.2 fun j ↦ condExp_smul (μ := μ) (n : ℝ)⁻¹
      (fun ω ↦ X j ω ^ 2) (ℱ j)] with ω hω
    simp only [hsq, hω, Pi.smul_apply, smul_eq_mul, mul_sum]
  -- The conditional Lindeberg sums of the array are nonnegative, and their means are the
  -- Lindeberg averages of `X`, so they tend to `0` in `L¹`, hence in probability.
  have hL' (ε : ℝ) (hε : 0 < ε) : TendstoInMeasure μ (fun (n : ℕ) ↦ ∑ j ∈ range n,
      μ[{ω | ε < |(√n)⁻¹ * X j ω|}.indicator (fun ω ↦ ((√n)⁻¹ * X j ω) ^ 2) | ℱ j]) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro η hη
    simp only [Pi.zero_apply, sub_zero]
    refine tendsto_measure_norm_ge_of_tendsto_integral_norm
      (.of_forall fun n ↦ (integrable_finsetSum' _ fun j _ ↦ integrable_condExp).norm)
      ((hL ε hε).congr' ?_) hη
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnn : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ μ[{ω | ε < |(√n)⁻¹ * X j ω|}.indicator
        (fun ω ↦ ((√n)⁻¹ * X j ω) ^ 2) | ℱ j] ω :=
      ae_all_iff.2 fun j ↦ condExp_nonneg
        (.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)
    symm
    calc _ = ∫ ω, ∑ j ∈ range n, μ[{ω | ε < |(√n)⁻¹ * X j ω|}.indicator
          (fun ω ↦ ((√n)⁻¹ * X j ω) ^ 2) | ℱ j] ω ∂μ :=
          integral_congr_ae (hnn.mono fun ω hω ↦ by
            rw [Finset.sum_apply]
            exact Real.norm_of_nonneg (sum_nonneg fun j _ ↦ hω j))
      _ = ∑ j ∈ range n, ∫ ω, {ω | ε < |(√n)⁻¹ * X j ω|}.indicator
          (fun ω ↦ ((√n)⁻¹ * X j ω) ^ 2) ω ∂μ := by
          rw [integral_finsetSum _ fun j _ ↦ integrable_condExp]
          exact sum_congr rfl fun j _ ↦ integral_condExp (ℱ.le j)
      _ = _ := by simp only [indicator_inv_sqrt_mul_sq hn, integral_const_mul, mul_sum]
  simpa only [← mul_sum] using hY.tendstoInDistribution_sum_of_condVar
    (fun _ j _ ↦ (hL2 j).const_mul _) σ2 hV' hL' hZ

/-- **The martingale central limit theorem for bounded martingale differences.** Let `X j` be
`ℱ (j + 1)`-measurable with `E[X j | ℱ j] = 0` and `|X j| ≤ B` almost everywhere for every `j`. If
the averages `n⁻¹ ∑_{j < n} E[(X j) ^ 2 | ℱ j]` of the conditional variances tend in probability
to a constant `σ² ≥ 0`, then `n^{-1/2} ∑_{j < n} X j` converges in law to any random variable `Z`
with law `N(0, σ²)`: the Lindeberg averages vanish as soon as `ε √n ≥ B`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_of_condVar_of_abs_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hadapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hmds : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0)
    (B : ℝ) (hB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ B) (σ2 : ℝ≥0)
    (hV : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n, μ[fun ω ↦ X j ω ^ 2 | ℱ j] ω) atTop
      (fun _ ↦ (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ * ∑ j ∈ range n, X j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  refine tendstoInDistribution_inv_sqrt_mul_sum_of_condVar hadapt
    (fun j ↦ MemLp.of_bound ((hadapt j).mono (ℱ.le _)).aestronglyMeasurable B
      ((hB j).mono fun ω hω ↦ by rwa [Real.norm_eq_abs])) hmds σ2 hV (fun ε hε ↦ ?_) hZ
  have hev : ∀ᶠ n : ℕ in atTop, B ≤ ε * √n :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hε).eventually_ge_atTop B
  refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
  have hzero (j : ℕ) : ∫ ω, {ω | ε * √n < |X j ω|}.indicator (fun ω ↦ X j ω ^ 2) ω ∂μ = 0 :=
    integral_eq_zero_of_ae ((hB j).mono fun ω hω ↦
      Set.indicator_of_notMem (fun h ↦ (not_lt.2 (hω.trans hn)) h) _)
  simp [hzero]

end MeasureTheory

end TauCeti
