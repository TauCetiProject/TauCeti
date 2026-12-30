/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.Hoeffding

/-!
# Azuma-Hoeffding inequality

This file proves the Azuma-Hoeffding tail bound for a finite sum of bounded martingale
differences, on an arbitrary measurable space with a measure of total mass at most `1`. An increment
whose conditional exponential moment is at most `exp (v * t ^ 2 / 2)` multiplies the
moment-generating function of the partial sum by at most that factor. By induction, the sum is
sub-Gaussian, and its variance proxy is the sum of the constants `v`. For bounded, conditionally
centered increments a conditional form of Hoeffding's lemma provides these constants, and the
Chernoff bound gives the tail.

In the bound `TauCeti.Probability.hasSubgaussianMGF_sum_range_of_predictable_mem_Icc` the interval
containing an increment may depend on the past: only its width has to be constant. The tail bounds
below are stated for fixed intervals. The two-sided bound for increments with `|Y i| ≤ b i` does not
need the first increment to be centered.

## Main results

* `TauCeti.Probability.integrable_exp_mul_and_mgf_add_sum_range_le`: the moment-generating function
  of an initial variable plus a sum of increments, from bounds on their conditional exponential
  moments;
* `TauCeti.Probability.hasSubgaussianMGF_sum_range_of_condExp_exp_mul_le`: a sum of increments whose
  conditional exponential moments are at most `exp (v i * t ^ 2 / 2)` is sub-Gaussian with variance
  proxy `∑ i < n, v i`;
* `TauCeti.Probability.hasSubgaussianMGF_sum_range_of_predictable_mem_Icc`: a sum of integrable
  martingale differences with values in predictable intervals of constant widths is sub-Gaussian;
* `TauCeti.Probability.measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences`: the
  one-sided Azuma-Hoeffding inequality with interval bounds;
* `TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences`: the
  one-sided Azuma-Hoeffding inequality for increments with `|Y i| ≤ b i`;
* `TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_mem_Icc_martingale_differences`: its
  two-sided interval-bounded form;
* `TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences`: the
  two-sided bounded-increment form.

## References

* K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku Mathematical Journal 19
  (1967), 357-367.
* C. McDiarmid, *On the method of bounded differences*, in *Surveys in Combinatorics*, 1989,
  London Math. Soc. Lecture Note Ser. 141, Cambridge Univ. Press (1989), 148-188.
* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University,
  Corollary 3.9 (intervals depending on the past).
* The statements for predictable intervals are adapted from LML
  (https://github.com/anhhuyalex/LML at commit 3e9c56282aa894f8ba05cd008cd6d399a2104501,
  Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/Moments/SubGaussian/AzumaPredictable.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **An initial variable plus conditionally controlled increments.** Let `S` and the
increments `Y i`, `i < n`, have exponential moments at every rate, and let the
conditional exponential moments of `Y i` given `ℱ i` be at most `exp (v i * t ^ 2 / 2)`. Let `S` be
known at time `0`, and `Y i` at time `i + 1` for `i < n - 1`; the last increment need not be, and
neither need `S` if `n = 0`. Then `S + ∑ i < n, Y i` has exponential moments at every rate, and its
moment-generating function at `t` is at most `exp ((∑ i < n, v i) * t ^ 2 / 2)` times that of
`S`. -/
theorem integrable_exp_mul_and_mgf_add_sum_range_le {ℱ : Filtration ℕ mΩ}
    {S : Ω → ℝ} {Y : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} (n : ℕ)
    (hSm : 0 < n → AEStronglyMeasurable[ℱ 0] S μ) (hS : ∀ t, Integrable (fun ω ↦ exp (t * S ω)) μ)
    (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ (i + 1)] (Y i) μ)
    (hint : ∀ i < n, ∀ t, Integrable (fun ω ↦ exp (t * Y i ω)) μ)
    (hmgf : ∀ i < n, ∀ t, μ[fun ω ↦ exp (t * Y i ω) | ℱ i] ≤ᵐ[μ] fun _ ↦ exp (v i * t ^ 2 / 2)) :
    (∀ t, Integrable (fun ω ↦ exp (t * (S ω + ∑ i ∈ Finset.range n, Y i ω))) μ) ∧
      ∀ t, mgf (fun ω ↦ S ω + ∑ i ∈ Finset.range n, Y i ω) μ t ≤
        exp ((∑ i ∈ Finset.range n, v i : ℝ≥0) * t ^ 2 / 2) * mgf S μ t := by
  have : IsFiniteMeasure μ := by simpa [integrable_const_iff, isFiniteMeasure_iff] using hS 0
  induction n with
  | zero => simpa using hS
  | succ n hn =>
    obtain ⟨h1, h2⟩ := hn (fun _ ↦ hSm n.succ_pos) (fun i hi ↦ hY i (by lia))
      (fun i hi ↦ hint i (by lia)) fun i hi ↦ hmgf i (by lia)
    have hm : AEStronglyMeasurable[ℱ n] (fun ω ↦ S ω + ∑ i ∈ Finset.range n, Y i ω) μ :=
      ((hSm n.succ_pos).mono (ℱ.mono n.zero_le)).add <|
        Finset.aestronglyMeasurable_fun_sum' _ fun i hi ↦ by
          have hi := Finset.mem_range.1 hi
          exact (hY i (by lia)).mono (ℱ.mono hi)
    have h3 (t : ℝ) :
        Integrable (fun ω ↦ exp (t * (S ω + ∑ i ∈ Finset.range n, Y i ω + Y n ω))) μ :=
      TauCeti.integrable_exp_mul_add_of_integrable_exp_two_mul (h1 _) (hint n n.lt_succ_self _)
    simp_rw [Finset.sum_range_succ _ n, ← add_assoc]
    refine ⟨h3, fun t ↦ (mgf_add_le_of_condExp_exp_mul_le (mΩ := mΩ) (ℱ.le n) hm (h1 t)
      (hint n n.lt_succ_self t) (hmgf n n.lt_succ_self t)).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (h2 t) (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← exp_add, NNReal.coe_add]
    ring_nf

/-- **A sum of conditionally sub-Gaussian increments.** On a space of total mass at most `1`, let
the increments `Y i`, `i < n`, have exponential moments at every rate, with conditional exponential
moments given `ℱ i` at most `exp (v i * t ^ 2 / 2)`. Let `Y i` be known at time `i + 1` for
`i < n - 1`; the last increment need not be. Then `∑ i < n, Y i` is sub-Gaussian with variance proxy
`∑ i < n, v i`. The increments may be unbounded, and no standard Borel space is needed. -/
theorem hasSubgaussianMGF_sum_range_of_condExp_exp_mul_le (hμ : μ Set.univ ≤ 1)
    {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} (n : ℕ)
    (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ (i + 1)] (Y i) μ)
    (hint : ∀ i < n, ∀ t, Integrable (fun ω ↦ exp (t * Y i ω)) μ)
    (hmgf : ∀ i < n, ∀ t, μ[fun ω ↦ exp (t * Y i ω) | ℱ i] ≤ᵐ[μ] fun _ ↦ exp (v i * t ^ 2 / 2)) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) (∑ i ∈ Finset.range n, v i) μ := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨h1, h2⟩ := integrable_exp_mul_and_mgf_add_sum_range_le (mΩ := mΩ) (S := fun _ ↦ 0) n
    (fun _ ↦ aestronglyMeasurable_const) (by simp) hY hint hmgf
  simp only [zero_add] at h1 h2
  refine ⟨h1, fun t ↦ (h2 t).trans (mul_le_of_le_one_right (exp_pos _).le ?_)⟩
  simpa [mgf, measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hμ

/-- **Azuma-Hoeffding inequality with predictable intervals.** Let the increments `Y i`, `i < n`, be
integrable, with conditional mean zero at time `i` and values in `[A i, A i + c i]`, where the end
`A i` is known at time `i` and the width `c i` is constant. Let `Y i` be known at time `i + 1` for
`i < n - 1`; the last increment need not be. Then `∑ i < n, Y i` is sub-Gaussian with the sum of the
Hoeffding variance proxies `(c i / 2) ^ 2`. The measure may have any total mass at most `1`. -/
theorem hasSubgaussianMGF_sum_range_of_predictable_mem_Icc (hμ : μ Set.univ ≤ 1)
    {ℱ : Filtration ℕ mΩ} {Y A : ℕ → Ω → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ (i + 1)] (Y i) μ) (hint : ∀ i < n, Integrable (Y i) μ)
    (hA : ∀ i < n, AEStronglyMeasurable[ℱ i] (A i) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (A i ω) (A i ω + c i))
    (hmean : ∀ i < n, μ[Y i | ℱ i] =ᵐ[μ] 0) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (∑ i ∈ Finset.range n, (‖c i‖₊ / 2) ^ 2) μ := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  refine hasSubgaussianMGF_sum_range_of_condExp_exp_mul_le (mΩ := mΩ) hμ n hY
    (fun i hi ↦ integrable_exp_mul_of_mem_Icc_of_condExp_eq_zero (mΩ := mΩ) (ℱ.le i) (hint i hi)
      (hA i hi) (hbound i hi) (hmean i hi)) fun i hi t ↦ ?_
  simpa using (hint i hi).condExp_exp_mul_le (mΩ := mΩ) (hA i hi) (hbound i hi) (hmean i hi) t

/-- If every increment before the last is known at its own time and the last one is almost
everywhere measurable, then all of them are almost everywhere measurable. -/
private theorem aemeasurable_of_lt {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {n : ℕ}
    (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ i] (Y i) μ)
    (hYm : 0 < n → AEMeasurable (Y (n - 1)) μ) {i : ℕ} (hi : i < n) : AEMeasurable (Y i) μ := by
  rcases (Nat.le_sub_one_of_lt hi).lt_or_eq with h | rfl
  · exact ((hY i h).mono (ℱ.le i)).aemeasurable
  · exact hYm (by lia)

/-- A sum of increments with values in fixed intervals, the first of mean zero and each later one
conditionally centered, is sub-Gaussian with the sum of the Hoeffding variance proxies. Each
increment is known at its own time, except that the last one need only be almost everywhere
measurable. The measure may have any total mass at most `1`. -/
theorem hasSubgaussianMGF_sum_range_of_mem_Icc (hμ : μ Set.univ ≤ 1) {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ} (n : ℕ) (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ i] (Y i) μ)
    (hYm : 0 < n → AEMeasurable (Y (n - 1)) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hmean0 : 0 < n → ∫ ω, Y 0 ω ∂μ = 0) (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (∑ i ∈ Finset.range n, (‖b i - a i‖₊ / 2) ^ 2) μ := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  -- Shift the filtration by one step and start it at the trivial σ-algebra.
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun i ↦ Nat.casesOn i ⊥ ℱ
      mono' := monotone_nat_of_le_succ fun i ↦ by
        cases i with
        | zero => exact bot_le
        | succ i => exact ℱ.mono i.le_succ
      le' := fun i ↦ by
        cases i with
        | zero => exact bot_le
        | succ i => exact ℱ.le i }
  have h𝒢0 : 𝒢 0 = ⊥ := rfl
  have h𝒢 (i : ℕ) : 𝒢 (i + 1) = ℱ i := rfl
  refine hasSubgaussianMGF_sum_range_of_predictable_mem_Icc hμ (ℱ := 𝒢) (A := fun i _ ↦ a i)
    (c := fun i ↦ b i - a i) n (fun i hi ↦ ?_)
    (fun i hi ↦ .of_mem_Icc (a i) (b i) (aemeasurable_of_lt hY hYm hi) (hbound i hi))
    (fun _ _ ↦ aestronglyMeasurable_const) (fun i hi ↦ ?_) fun i hi ↦ ?_
  · rw [h𝒢]
    exact hY i hi
  · simpa only [add_sub_cancel] using hbound i hi
  · cases i with
    | zero =>
      rw [h𝒢0]
      filter_upwards [condExp_bot_ae_eq (μ := μ) (Y 0)] with ω h
      rw [h, hmean0 hi, smul_zero, Pi.zero_apply]
    | succ i =>
      rw [h𝒢]
      exact hmean i (by lia)

/-- **Azuma-Hoeffding inequality for interval-bounded martingale differences.** On a space of total
mass at most `1`, let `Y i`, `i < n`, take values in `[a i, b i]` almost surely, with mean zero for
`i = 0` and conditional mean zero at each later step. Each of them is known at time `i`, except that
the last one need only be almost everywhere measurable. Then the upper tail is bounded using
Hoeffding's variance proxy `∑ i < n, ((‖b i - a i‖₊ / 2) ^ 2)`. -/
theorem measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences
    (hμ : μ Set.univ ≤ 1) {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (n : ℕ) (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ i] (Y i) μ)
    (hYm : 0 < n → AEMeasurable (Y (n - 1)) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hmean0 : 0 < n → ∫ ω, Y 0 ω ∂μ = 0)
    (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      exp (-ε ^ 2 /
        (2 * ∑ i ∈ Finset.range n, ((‖b i - a i‖₊ / 2) ^ 2 : ℝ))) := by
  simpa using
    (hasSubgaussianMGF_sum_range_of_mem_Icc hμ n hY hYm hbound hmean0 hmean).measure_ge_le hε

/-- **Azuma-Hoeffding inequality.** Let `Y i`, `i < n`, be martingale differences with `|Y i| ≤ b i`
almost surely, mean zero at time zero, and conditional mean zero at each later step. Each of them is
known at time `i`, except that the last one need only be almost everywhere measurable, and the total
mass is at most `1`. Then the upper tail of the sum is bounded by
`exp (-ε ^ 2 / (2 * ∑ i < n, b i ^ 2))`. -/
theorem measureReal_sum_range_ge_le_of_bounded_martingale_differences
    (hμ : μ Set.univ ≤ 1) {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ≥0}
    (n : ℕ) (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ i] (Y i) μ)
    (hYm : 0 < n → AEMeasurable (Y (n - 1)) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ))
    (hmean0 : 0 < n → ∫ ω, Y 0 ω ∂μ = 0)
    (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2)) := by
  have hIcc : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-(b i : ℝ)) (b i : ℝ) := by
    intro i hi
    filter_upwards [hbound i hi] with ω hω
    exact abs_le.mp hω
  have hterm (i : ℕ) :
      ((‖(b i : ℝ) - -(b i : ℝ)‖₊ / 2) ^ 2 : ℝ) = (b i : ℝ) ^ 2 := by
    simp only [coe_nnNorm, Real.norm_eq_abs, sub_neg_eq_add]
    rw [abs_of_nonneg (by positivity : 0 ≤ (b i : ℝ) + (b i : ℝ))]
    ring
  have hbound' := measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences
      (a := fun i => -(b i : ℝ)) (b := fun i => (b i : ℝ))
      hμ n hY hYm hIcc hmean0 hmean hε
  simp_rw [hterm] at hbound'
  exact hbound'

/-- **Two-sided Azuma-Hoeffding inequality for interval-bounded martingale differences.** On a space
of total mass at most `1`, let `Y i`, `i < n`, take values in `[a i, b i]` almost surely, with mean
zero for `i = 0` and conditional mean zero at each later step. Each of them is known at time `i`,
except that the last one need only be almost everywhere measurable. Then the `μ`-mass of the event
that the absolute value of the sum is at least `ε` is at most twice the one-sided bound. -/
theorem measureReal_abs_sum_range_ge_le_of_mem_Icc_martingale_differences
    (hμ : μ Set.univ ≤ 1) {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (n : ℕ) (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ i] (Y i) μ)
    (hYm : 0 < n → AEMeasurable (Y (n - 1)) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hmean0 : 0 < n → ∫ ω, Y 0 ω ∂μ = 0)
    (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * exp (-ε ^ 2 /
        (2 * ∑ i ∈ Finset.range n, ((‖b i - a i‖₊ / 2) ^ 2 : ℝ))) := by
  simpa using (hasSubgaussianMGF_sum_range_of_mem_Icc hμ n hY hYm hbound hmean0
    hmean).measureReal_abs_ge_le hε

/-- On a space of total mass at most `1`, a random variable `X` with `|X| ≤ b` almost surely has
`E exp (t X) + E exp (-t X) ≤ 2 exp (b² t² / 2)`, whether or not it is centered. -/
private theorem mgf_add_mgf_neg_le_of_abs_le (hμ : μ Set.univ ≤ 1) {X : Ω → ℝ} {b : ℝ≥0}
    (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ b) (t : ℝ) :
    mgf X μ t + mgf X μ (-t) ≤ 2 * exp ((b ^ 2 : ℝ≥0) * t ^ 2 / 2) := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have h1 : μ.real Set.univ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hμ
  have hinv : (fun ω ↦ exp (-t * X ω)) = (fun ω ↦ exp (t * X ω))⁻¹ := by
    ext ω; rw [Pi.inv_apply, ← exp_neg, neg_mul]
  by_cases hm : AEMeasurable (fun ω ↦ exp (t * X ω)) μ
  swap
  -- If `exp (t X)` is not measurable, then neither is `exp (-t X)`, and both integrals are `0`.
  · rw [mgf, mgf, integral_undef fun h ↦ hm h.aemeasurable,
      integral_undef fun h ↦ hm (by simpa only [hinv, inv_inv] using h.aemeasurable.inv), add_zero]
    positivity
  have hX : Integrable (fun ω ↦ exp (t * X ω)) μ := .of_bound hm.aestronglyMeasurable
    (exp (|t| * b)) (hbound.mono fun ω h ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le (by gcongr)))
  have hX' : Integrable (fun ω ↦ exp (-t * X ω)) μ := .of_bound
    (hinv ▸ hm.inv.aestronglyMeasurable) (exp (|t| * b)) (hbound.mono fun ω h ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le (by rw [abs_neg]; gcongr)))
  rw [mgf, mgf, ← integral_add hX hX']
  calc ∫ ω, exp (t * X ω) + exp (-t * X ω) ∂μ ≤ ∫ _, 2 * exp ((b ^ 2 : ℝ≥0) * t ^ 2 / 2) ∂μ := by
        refine integral_mono_ae (hX.add hX') (integrable_const _) ?_
        filter_upwards [hbound] with ω hω
        have hcosh := cosh_le_exp_half_sq (t * X ω)
        have hsq : (t * X ω) ^ 2 / 2 ≤ (b ^ 2 : ℝ≥0) * t ^ 2 / 2 := by
          rw [mul_pow, NNReal.coe_pow, mul_comm (t ^ 2), ← sq_abs (X ω)]
          gcongr
        rw [cosh_eq, ← neg_mul] at hcosh
        linarith [exp_le_exp.2 hsq]
    _ = μ.real Set.univ * (2 * exp ((b ^ 2 : ℝ≥0) * t ^ 2 / 2)) := by
        rw [integral_const, smul_eq_mul]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h1

/-- **Two-sided Azuma-Hoeffding inequality.** On a space of total mass at most `1`, let
`|Y i| ≤ b i` almost surely for `i < n`, with conditional mean zero at each step after the first.
The first increment need not be centered. Each increment is known at time `i`, except that the last
one need only be almost everywhere measurable. Then the `μ`-mass of the event that the absolute
value of the sum is at least `ε` is at most `2 * exp (-ε ^ 2 / (2 * ∑ i < n, b i ^ 2))`. -/
theorem measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
    (hμ : μ Set.univ ≤ 1) {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ≥0}
    (n : ℕ) (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ i] (Y i) μ)
    (hYm : 0 < n → AEMeasurable (Y (n - 1)) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ))
    (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2)) := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  cases n with
  | zero =>
    simpa using ((hasSubgaussianMGF_fun_zero_iff (c := 0)).2 hμ).measureReal_abs_ge_le hε
  | succ n =>
  have hm {i : ℕ} (hi : i < n + 1) : AEMeasurable (Y i) μ := aemeasurable_of_lt hY hYm hi
  have hIcc (i : ℕ) (hi : i < n + 1) : ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-(b i : ℝ)) (b i) :=
    (hbound i hi).mono fun _ ↦ abs_le.1
  have hexp (i : ℕ) (hi : i < n + 1) (t : ℝ) : Integrable (fun ω ↦ exp (t * Y i ω)) μ :=
    integrable_exp_mul_of_mem_Icc (hm hi) (hIcc i hi)
  -- The first increment is the initial variable, and Hoeffding's lemma controls the later ones.
  obtain ⟨h1, h2⟩ := integrable_exp_mul_and_mgf_add_sum_range_le (mΩ := mΩ) (ℱ := ℱ) (S := Y 0)
    (Y := fun i ↦ Y (i + 1)) (v := fun i ↦ b (i + 1) ^ 2) n (fun hn ↦ hY 0 (by lia))
    (hexp 0 n.succ_pos) (fun i hi ↦ hY (i + 1) (by lia)) (fun i hi ↦ hexp (i + 1) (by lia))
    fun i hi t ↦ by
      have h := (Integrable.of_mem_Icc _ _ (hm (by lia)) (hIcc (i + 1) (by lia))).condExp_exp_mul_le
        (mΩ := mΩ) (m := ℱ i) (A := fun _ ↦ -(b (i + 1) : ℝ)) (c := 2 * b (i + 1))
        aestronglyMeasurable_const (by simpa [two_mul] using hIcc (i + 1) (by lia)) (hmean i hi) t
      simpa using h
  have hsum (ω : Ω) : Y 0 ω + ∑ i ∈ Finset.range n, Y (i + 1) ω =
      ∑ i ∈ Finset.range (n + 1), Y i ω := by
    rw [Finset.sum_range_succ', add_comm]
  simp only [hsum] at h1 h2
  have h3 (t : ℝ) := mgf_add_mgf_neg_le_of_abs_le hμ (hbound 0 n.succ_pos) t
  have h4 := measureReal_abs_ge_le_of_mgf_add_mgf_neg_le
    (c := ∑ i ∈ Finset.range (n + 1), b i ^ 2) h1 (fun t ↦ ?_) hε
  · simpa using h4
  refine (add_le_add (h2 t) (h2 (-t))).trans ?_
  rw [neg_sq, ← mul_add]
  refine (mul_le_mul_of_nonneg_left (h3 t) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← exp_add, Finset.sum_range_succ', NNReal.coe_add]
  ring_nf

end TauCeti.Probability
