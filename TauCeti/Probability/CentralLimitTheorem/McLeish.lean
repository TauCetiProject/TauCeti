/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Martingale.Difference.Array
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Algebra.BigOperators.Finset.LayerCake
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Lebesgue.Supremum
import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence

/-!
# McLeish's central limit theorem for martingale difference arrays

Let `X` be a martingale difference array on a probability space `(Ω, μ)`: row `n` has the entries
`X n j`, `j < k n`, each measurable for the next σ-algebra of the row filtration `ℱ n` and
conditionally centred given the current one. If the row maxima `maxⱼ |X n j|` are bounded in `L²`
and tend to `0` in probability, and the sums of squares `∑ⱼ (X n j) ^ 2` tend in probability to a
constant `σ² ≥ 0`, then the row sums `∑ⱼ X n j` converge in law to the centred Gaussian law
`N(0, σ²)` (`TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_sum_sq`).
The filtrations of different rows need not be related, and `σ² = 0` is allowed, the limit being
then the Dirac mass at `0`.

This is the basic central limit theorem for martingales: the theorem with conditional variances in
place of sums of squares, and the central limit theorems for a single martingale difference
sequence, can be deduced from it.

## Implementation notes

The proof is McLeish's product method. By Lévy's continuity theorem it suffices to show
`E exp (i t Sₙ) → exp (-σ² t² / 2)` for every real `t`, where `Sₙ` is the row sum.

* Each row is first stopped before its partial sum of squares exceeds `σ² + 1`: entry `j` is kept
  on the event `{∑_{i < j} (X n i) ^ 2 ≤ σ² + 1}` of the previous σ-algebra. The stopped array is
  again a martingale difference array, and it agrees with `X` on `{∑ⱼ (X n j) ^ 2 ≤ σ² + 1}`, whose
  probability tends to `1`; by Slutsky's lemma it suffices to treat the stopped array.
* For real `x` with `|x| ≤ 1`, `exp (i x) = (1 + i x) exp (-x ^ 2 / 2)` up to `|x| ^ 3`. Hence
  `exp (i t Sₙ) = Tₙ exp (-t² Vₙ / 2)` up to `|t| ^ 3 maxⱼ |X n j| Vₙ`, where
  `Tₙ = ∏ⱼ (1 + i t X n j)` and `Vₙ = ∑ⱼ (X n j) ^ 2`.
* `E Tₙ = 1`, by conditioning successively on `ℱ n j`.
* After stopping, `|Tₙ| ^ 2 = ∏ⱼ (1 + t² (X n j) ^ 2)` is at most
  `exp (t² (σ² + 1)) (1 + t² maxⱼ (X n j) ^ 2)`, so `Tₙ` is bounded in `L²`.
* With `c = exp (-σ² t² / 2)`, `E exp (i t Sₙ) - c = E [exp (i t Sₙ) - Tₙ c]`. The integrands tend
  to `0` in probability and are bounded in `L²`, so their integrals tend to `0`.

## Main results

* `TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_sum_sq`: McLeish's
  central limit theorem.
* `TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_mul_of_sum_sq`: the theorem
  for rows with bounded weights, each measurable for the previous σ-algebra.
* `TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_Ico_of_sum_sq`: the theorem
  for the entries between two stopping times;
  `TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInMeasure_sum_Ico_of_sum_sq` is the case of
  variance `0`, for a finite measure.
* `TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_mul_sum_range_of_sum_sq`:
  the theorem for linear combinations of row sums truncated at several lengths.
* `TauCeti.MeasureTheory.lintegral_sq_sup_nnnorm_inv_sqrt_mul_le`: the condition on the row maxima
  for the array `Y j / √n` of a sequence bounded in `L²`.

## References

* D. L. McLeish, *Dependent central limit theorems and invariance principles*, Ann. Probab. 2
  (1974), 620–628.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, §8.2 (martingale difference
  arrays, p. 397).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Complex
open scoped NNReal ENNReal Topology

namespace TauCeti

namespace MeasureTheory

namespace IsMartingaleDiffArray

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : ℕ → Filtration ℕ m₀}
  {k : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ}

/-! ### Row maxima -/

/-- The row maximum `maxⱼ |X n j|` over `j < k n`, as a real number; `0` for an empty row. -/
private noncomputable def rowMax (k : ℕ → ℕ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0)

/-- `rowMax` unfolded, in the form used in the hypotheses of McLeish's theorem. -/
private lemma rowMax_eq :
    rowMax k X = fun n ω ↦ (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ) := rfl

private lemma rowMax_nonneg (n : ℕ) (ω : Ω) : 0 ≤ rowMax k X n ω := NNReal.coe_nonneg _

private lemma abs_le_rowMax {n j : ℕ} (hj : j < k n) (ω : Ω) : |X n j ω| ≤ rowMax k X n ω := by
  have h : ‖X n j ω‖₊ ≤ (range (k n)).sup fun j ↦ ‖X n j ω‖₊ :=
    Finset.le_sup (f := fun j ↦ ‖X n j ω‖₊) (mem_range.2 hj)
  rw [← Real.norm_eq_abs, ← coe_nnNorm]
  exact_mod_cast h

private lemma measurable_rowMax (hX : IsMartingaleDiffArray μ ℱ k X) (n : ℕ) :
    Measurable (rowMax k X n) := by
  have h : Measurable ((range (k n)).sup fun j ω ↦ ‖X n j ω‖₊) :=
    Finset.sup_induction measurable_const (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun j hj ↦
      (hX.measurable (mem_range.1 hj)).nnNorm
  have he : rowMax k X n = fun ω ↦ (((range (k n)).sup fun j ω ↦ ‖X n j ω‖₊) ω : ℝ) := by
    ext ω
    simp [rowMax, Finset.sup_apply]
  rw [he]
  exact measurable_coe_nnreal_real.comp h

/-- The `L²` bound on the row maxima, as a real integral. -/
private lemma integrable_rowMax_sq (hX : IsMartingaleDiffArray μ ℱ k X) {C : ℝ≥0} {n : ℕ}
    (hC : ∫⁻ ω, (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C) :
    Integrable (fun ω ↦ rowMax k X n ω ^ 2) μ ∧ ∫ ω, rowMax k X n ω ^ 2 ∂μ ≤ C := by
  have h0 : 0 ≤ᵐ[μ] fun ω ↦ rowMax k X n ω ^ 2 := ae_of_all _ fun ω ↦ sq_nonneg _
  have hm : AEStronglyMeasurable (fun ω ↦ rowMax k X n ω ^ 2) μ :=
    ((measurable_rowMax hX n).pow_const 2).aestronglyMeasurable
  have hl : ∫⁻ ω, ENNReal.ofReal (rowMax k X n ω ^ 2) ∂μ ≤ C := by
    refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) hC
    rw [ENNReal.ofReal_pow (rowMax_nonneg n ω), rowMax, ENNReal.ofReal_coe_nnreal]
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (hl.trans_lt ENNReal.coe_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg (hl.trans_eq (ENNReal.ofReal_coe_nnreal).symm)

/-! ### Stopping a row before its sum of squares exceeds a level -/

/-- Entry `j` of row `n` of `X`, kept while the partial sum of squares `∑_{i < j} (X n i) ^ 2` of
the earlier entries is at most `c`, and replaced by `0` afterwards. -/
private noncomputable def stopSq (X : ℕ → ℕ → Ω → ℝ) (c : ℝ) (n j : ℕ) : Ω → ℝ :=
  {ω | ∑ i ∈ range j, X n i ω ^ 2 ≤ c}.indicator (X n j)

private lemma stopSq_isMartingaleDiffArray (hX : IsMartingaleDiffArray μ ℱ k X) (c : ℝ) :
    IsMartingaleDiffArray μ ℱ k (stopSq X c) :=
  hX.indicator fun _ _ hj ↦ measurableSet_le (Finset.measurable_sum _ fun _ hi ↦
    (hX.measurable_of_lt ((mem_range.1 hi).trans hj) (mem_range.1 hi)).pow_const 2)
    measurable_const

private lemma abs_stopSq_le (c : ℝ) (n j : ℕ) (ω : Ω) : |stopSq X c n j ω| ≤ |X n j ω| := by
  simpa only [stopSq, Real.norm_eq_abs] using norm_indicator_le_norm_self (X n j) ω

private lemma stopSq_eq {c : ℝ} {n : ℕ} {ω : Ω} (hω : ∑ j ∈ range (k n), X n j ω ^ 2 ≤ c) {j : ℕ}
    (hj : j < k n) : stopSq X c n j ω = X n j ω :=
  Set.indicator_of_mem ((sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hj.le)
    fun _ _ _ ↦ sq_nonneg _).trans hω) _

private lemma sum_range_stopSq_sq_le {c : ℝ} {n j : ℕ} {ω : Ω} (h : stopSq X c n j ω ≠ 0) :
    ∑ i ∈ range j, stopSq X c n i ω ^ 2 ≤ c := by
  refine (sum_le_sum fun i _ ↦ ?_).trans (Set.mem_of_indicator_ne_zero h)
  rw [← sq_abs, ← sq_abs (X n i ω)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_stopSq_le c n i ω) 2

/-! ### The product martingale -/

/-- The product `∏_{j < i} (1 + i t X n j)` of the first `i` factors of row `n`. -/
private noncomputable def charProd (X : ℕ → ℕ → Ω → ℝ) (t : ℝ) (n i : ℕ) (ω : Ω) : ℂ :=
  ∏ j ∈ range i, (1 + ((t * X n j ω : ℝ) : ℂ) * I)

private lemma measurable_charProd (hX : IsMartingaleDiffArray μ ℱ k X) (t : ℝ) {n i : ℕ}
    (hi : i ≤ k n) : StronglyMeasurable[ℱ n i] (charProd X t n i) := by
  refine Measurable.stronglyMeasurable (Finset.measurable_prod _ fun j hj ↦ ?_)
  have h := hX.measurable_of_lt ((mem_range.1 hj).trans_le hi) (mem_range.1 hj)
  fun_prop

/-- **The product martingale has mean one.** If the partial products `∏_{j < i} (1 + i t X n j)`
and their products with the next entry are integrable, then `E ∏_{j < k n} (1 + i t X n j) = 1`:
each new factor `1 + i t X n i` has conditional mean `1` given `ℱ n i`. -/
private lemma integral_charProd [IsProbabilityMeasure μ] (hX : IsMartingaleDiffArray μ ℱ k X)
    (t : ℝ) (n : ℕ) (hP : ∀ i < k n, Integrable (charProd X t n i) μ)
    (hXP : ∀ i < k n, Integrable (fun ω ↦ X n i ω • charProd X t n i ω) μ) :
    ∫ ω, charProd X t n (k n) ω ∂μ = 1 := by
  suffices h : ∀ i ≤ k n, ∫ ω, charProd X t n i ω ∂μ = 1 from h _ le_rfl
  intro i
  induction i with
  | zero => intro _; simp [charProd]
  | succ i ih =>
    intro hi
    have hi' : i < k n := Nat.lt_of_succ_le hi
    have hzero : ∫ ω, X n i ω • charProd X t n i ω ∂μ = 0 := by
      rw [← integral_condExp ((ℱ n).le i)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [condExp_smul_of_aestronglyMeasurable_right (hX.integrable hi') (hXP i hi')
        (measurable_charProd hX t hi'.le).aestronglyMeasurable, hX.condExp_eq_zero hi']
        with ω h₁ h₂
      refine h₁.trans ?_
      simp [h₂]
    have hsplit : charProd X t n (i + 1) =
        fun ω ↦ charProd X t n i ω + (t * I) * (X n i ω • charProd X t n i ω) := by
      ext ω
      rw [charProd, prod_range_succ, ← charProd, real_smul]
      push_cast
      ring
    rw [hsplit, integral_add (hP i hi') ((hXP i hi').const_mul _), integral_const_mul, hzero,
      ih hi'.le, mul_zero, add_zero]

/-! ### Bounds on the products of a stopped array -/

/-- Before a nonzero entry of the stopped array, the product has squared norm at most
`exp (t² c)`. -/
private lemma sq_norm_charProd_stopSq_le_exp {c t : ℝ} {n i : ℕ} {ω : Ω}
    (h : stopSq X c n i ω ≠ 0) : ‖charProd (stopSq X c) t n i ω‖ ^ 2 ≤ Real.exp (t ^ 2 * c) := by
  rw [charProd, sq_norm_prod_one_add_ofReal_mul_I]
  refine (Real.prod_one_add_le_exp_sum _ fun j ↦ sq_nonneg _).trans (Real.exp_le_exp.2 ?_)
  simp_rw [mul_pow, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_range_stopSq_sq_le h) (sq_nonneg t)

/-- Pointwise, the products of the stopped array `Y = stopSq X c` satisfy
`‖∏_{j < i} (1 + i t Y n j)‖² ≤ exp (t² c) * (1 + t² maxⱼ (X n j) ^ 2)`. -/
private lemma sq_norm_charProd_stopSq_le {c : ℝ} (hc : 0 ≤ c) (t : ℝ) {n i : ℕ} (hi : i ≤ k n)
    (ω : Ω) : ‖charProd (stopSq X c) t n i ω‖ ^ 2 ≤
      Real.exp (t ^ 2 * c) * (1 + t ^ 2 * rowMax k X n ω ^ 2) := by
  rw [charProd, sq_norm_prod_one_add_ofReal_mul_I]
  refine prod_range_one_add_le_exp_mul_one_add (by positivity) (by positivity)
    (fun j _ ↦ sq_nonneg _) (fun j hj ↦ ?_) fun j _ h ↦ ?_
  · rw [mul_pow, ← sq_abs (stopSq X c n j ω)]
    gcongr
    exact (abs_stopSq_le c n j ω).trans (abs_le_rowMax (hj.trans_le hi) ω)
  · have h' : stopSq X c n j ω ≠ 0 := fun h0 ↦ h (by simp [h0])
    simp_rw [mul_pow, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_range_stopSq_sq_le h') (sq_nonneg t)

private lemma aestronglyMeasurable_charProd_stopSq (hX : IsMartingaleDiffArray μ ℱ k X) (c t : ℝ)
    {n i : ℕ} (hi : i ≤ k n) : AEStronglyMeasurable (charProd (stopSq X c) t n i) μ :=
  ((measurable_charProd (stopSq_isMartingaleDiffArray hX c) t hi).mono
    ((ℱ n).le i)).aestronglyMeasurable

private lemma integrable_sq_norm_charProd_stopSq [IsFiniteMeasure μ]
    (hX : IsMartingaleDiffArray μ ℱ k X) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) {n i : ℕ} (hi : i ≤ k n)
    (hM : Integrable (fun ω ↦ rowMax k X n ω ^ 2) μ) :
    Integrable (fun ω ↦ ‖charProd (stopSq X c) t n i ω‖ ^ 2) μ := by
  refine Integrable.mono' (((integrable_const 1).add (hM.const_mul (t ^ 2))).const_mul
    (Real.exp (t ^ 2 * c))) ((aestronglyMeasurable_charProd_stopSq hX c t hi).norm.pow 2)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_norm_charProd_stopSq_le hc t hi ω

private lemma integrable_charProd_stopSq [IsFiniteMeasure μ] (hX : IsMartingaleDiffArray μ ℱ k X)
    {c : ℝ} (hc : 0 ≤ c) (t : ℝ) {n i : ℕ} (hi : i ≤ k n)
    (hM : Integrable (fun ω ↦ rowMax k X n ω ^ 2) μ) :
    Integrable (charProd (stopSq X c) t n i) μ :=
  ((memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_charProd_stopSq hX c t hi)).2
    (integrable_sq_norm_charProd_stopSq hX hc t hi hM)).integrable one_le_two

private lemma integrable_smul_charProd_stopSq
    (hX : IsMartingaleDiffArray μ ℱ k X) (c t : ℝ) {n i : ℕ} (hi : i < k n) :
    Integrable (fun ω ↦ stopSq X c n i ω • charProd (stopSq X c) t n i ω) μ := by
  have hY := stopSq_isMartingaleDiffArray hX c
  refine Integrable.mono' ((hY.integrable hi).norm.mul_const √(Real.exp (t ^ 2 * c)))
    ((hY.integrable hi).aestronglyMeasurable.smul
      (aestronglyMeasurable_charProd_stopSq hX c t hi.le))
    (ae_of_all _ fun ω ↦ ?_)
  rw [norm_smul]
  by_cases h : stopSq X c n i ω = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (sq_norm_charProd_stopSq_le_exp h))
      (norm_nonneg _)

/-! ### The pointwise estimate -/

/-- **The product factorization of a row.** If `|t| maxⱼ |X n j| ≤ 1`, the integrand
`exp (i t Sₙ) - Tₙ exp (-t² σ² / 2)` of the row stopped at level `c` is bounded by
`|t| maxⱼ |X n j| t² Vₙ + |Tₙ| (t² / 2) |Vₙ - σ²|`, where `Vₙ` is the sum of squares. -/
private lemma norm_exp_sub_charProd_mul_le (c : ℝ) {t σ2 : ℝ} (hσ : 0 ≤ σ2) {n : ℕ} {ω : Ω}
    (ht : |t| * rowMax k X n ω ≤ 1) :
    ‖exp ((∑ j ∈ range (k n), t * stopSq X c n j ω : ℝ) * I) -
        charProd (stopSq X c) t n (k n) ω * Real.exp (-(t ^ 2 * σ2 / 2))‖ ≤
      |t| * rowMax k X n ω * (t ^ 2 * ∑ j ∈ range (k n), stopSq X c n j ω ^ 2) +
        ‖charProd (stopSq X c) t n (k n) ω‖ *
          (t ^ 2 / 2 * |∑ j ∈ range (k n), stopSq X c n j ω ^ 2 - σ2|) := by
  set V := ∑ j ∈ range (k n), stopSq X c n j ω ^ 2
  have hsq : ∑ j ∈ range (k n), (t * stopSq X c n j ω) ^ 2 = t ^ 2 * V := by
    simp_rw [V, mul_pow, ← mul_sum]
  have h1 := norm_exp_ofReal_sum_mul_I_sub_prod_mul_exp_le (range (k n))
    (x := fun j ↦ t * stopSq X c n j ω) (B := |t| * rowMax k X n ω) (fun j hj ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_stopSq_le c n j ω).trans
        (abs_le_rowMax (mem_range.1 hj) ω)) (abs_nonneg t)) ht
  rw [hsq] at h1
  have h2 : |Real.exp (-(t ^ 2 * V / 2)) - Real.exp (-(t ^ 2 * σ2 / 2))| ≤
      t ^ 2 / 2 * |V - σ2| := by
    have h := Real.abs_exp_sub_exp_le (M := 0) (a := -(t ^ 2 * V / 2))
      (b := -(t ^ 2 * σ2 / 2)) (by simp only [Left.neg_nonpos_iff]; positivity)
      (by simp only [Left.neg_nonpos_iff]; positivity)
    rw [Real.exp_zero, one_mul] at h
    refine h.trans_eq ?_
    rw [show -(t ^ 2 * V / 2) - -(t ^ 2 * σ2 / 2) = t ^ 2 / 2 * (σ2 - V) by ring, abs_mul,
      abs_of_nonneg (by positivity), abs_sub_comm]
  have hsplit : exp ((∑ j ∈ range (k n), t * stopSq X c n j ω : ℝ) * I) -
      charProd (stopSq X c) t n (k n) ω * Real.exp (-(t ^ 2 * σ2 / 2)) =
      (exp ((∑ j ∈ range (k n), t * stopSq X c n j ω : ℝ) * I) -
        charProd (stopSq X c) t n (k n) ω * Real.exp (-(t ^ 2 * V / 2))) +
      charProd (stopSq X c) t n (k n) ω *
        ((Real.exp (-(t ^ 2 * V / 2)) - Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  gcongr

/-- On the event where the row maximum is below `η`, the sum of squares is within `δ ≤ 1` of `σ²`
and the product is below `L`, the row is not stopped, and the integrand
`exp (i t Sₙ) - Tₙ exp (-t² σ² / 2)` is at most `|t| ^ 3 (σ² + 1) η + L t² δ`. -/
private lemma norm_exp_sub_charProd_mul_le_of_good {σ2 : ℝ≥0} {t η δ L : ℝ} {n : ℕ} {ω : Ω}
    (hη : |t| * η ≤ 1) (hδ : δ ≤ 1) (hM : rowMax k X n ω < η)
    (hV : |∑ j ∈ range (k n), X n j ω ^ 2 - σ2| < δ)
    (hT : ‖charProd (stopSq X (σ2 + 1)) t n (k n) ω‖ < L) :
    ‖exp ((∑ j ∈ range (k n), t * stopSq X (σ2 + 1) n j ω : ℝ) * I) -
        charProd (stopSq X (σ2 + 1)) t n (k n) ω * Real.exp (-(t ^ 2 * σ2 / 2))‖ ≤
      |t| ^ 3 * (σ2 + 1) * η + L * t ^ 2 * δ := by
  have hM0 := rowMax_nonneg (k := k) (X := X) n ω
  have hVc : ∑ j ∈ range (k n), X n j ω ^ 2 ≤ σ2 + 1 := by linarith [(abs_lt.1 hV).2]
  have hYX : ∑ j ∈ range (k n), stopSq X (σ2 + 1) n j ω ^ 2 = ∑ j ∈ range (k n), X n j ω ^ 2 :=
    sum_congr rfl fun j hj ↦ by rw [stopSq_eq hVc (mem_range.1 hj)]
  have hb := norm_exp_sub_charProd_mul_le (σ2 + 1 : ℝ) σ2.coe_nonneg
    ((mul_le_mul_of_nonneg_left hM.le (abs_nonneg t)).trans hη)
  rw [hYX] at hb
  refine hb.trans (add_le_add ?_ ?_)
  · have h3 : |t| ^ 3 = |t| * t ^ 2 := by rw [_root_.pow_succ', sq_abs]
    have := mul_le_mul hM.le hVc (sum_nonneg fun _ _ ↦ sq_nonneg _) (hM0.trans hM.le)
    calc |t| * rowMax k X n ω * (t ^ 2 * ∑ j ∈ range (k n), X n j ω ^ 2)
        = |t| * t ^ 2 * (rowMax k X n ω * ∑ j ∈ range (k n), X n j ω ^ 2) := by ring
      _ ≤ |t| * t ^ 2 * (η * (σ2 + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = |t| ^ 3 * (σ2 + 1) * η := by rw [h3]; ring
  · have := mul_le_mul hT.le (show t ^ 2 / 2 * |∑ j ∈ range (k n), X n j ω ^ 2 - σ2| ≤ t ^ 2 * δ
      by nlinarith [sq_nonneg t, abs_nonneg (∑ j ∈ range (k n), X n j ω ^ 2 - σ2)])
      (by positivity) ((norm_nonneg _).trans hT.le)
    linarith

private lemma aestronglyMeasurable_exp_sum_mul_I (hX : IsMartingaleDiffArray μ ℱ k X) (t : ℝ)
    (n : ℕ) : AEStronglyMeasurable (fun ω ↦ exp ((∑ j ∈ range (k n), t * X n j ω : ℝ) * I)) μ := by
  have h : Measurable fun ω ↦ ∑ j ∈ range (k n), t * X n j ω := by
    simpa only [← mul_sum] using (hX.measurable_sum_range n).const_mul t
  exact (by fun_prop : Measurable _).aestronglyMeasurable

/-! ### Convergence of the characteristic functions -/

section Limit

variable [IsProbabilityMeasure μ]

private lemma integral_sq_norm_charProd_stopSq_le (hX : IsMartingaleDiffArray μ ℱ k X) {c : ℝ}
    (hc : 0 ≤ c) (t : ℝ) {n : ℕ} (hM : Integrable (fun ω ↦ rowMax k X n ω ^ 2) μ) {C₀ : ℝ}
    (hC₀ : ∫ ω, rowMax k X n ω ^ 2 ∂μ ≤ C₀) :
    ∫ ω, ‖charProd (stopSq X c) t n (k n) ω‖ ^ 2 ∂μ ≤
      Real.exp (t ^ 2 * c) * (1 + t ^ 2 * C₀) := by
  have hb : Integrable (fun ω ↦ Real.exp (t ^ 2 * c) * (1 + t ^ 2 * rowMax k X n ω ^ 2)) μ :=
    ((integrable_const 1).add (hM.const_mul (t ^ 2))).const_mul _
  refine (integral_mono (integrable_sq_norm_charProd_stopSq hX hc t le_rfl hM) hb
    (sq_norm_charProd_stopSq_le hc t le_rfl)).trans ?_
  rw [integral_const_mul, integral_add (integrable_const 1) (hM.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  gcongr

/-- **Markov's inequality for the products.** `P(L ≤ ‖Tₙ‖) ≤ exp (t² c) (1 + t² C₀) / L²`. -/
private lemma measureReal_norm_charProd_stopSq_le (hX : IsMartingaleDiffArray μ ℱ k X) {c : ℝ}
    (hc : 0 ≤ c) (t : ℝ) {n : ℕ} (hM : Integrable (fun ω ↦ rowMax k X n ω ^ 2) μ) {C₀ : ℝ}
    (hC₀ : ∫ ω, rowMax k X n ω ^ 2 ∂μ ≤ C₀) {L : ℝ} (hL : 0 < L) :
    μ.real {ω | L ≤ ‖charProd (stopSq X c) t n (k n) ω‖} ≤
      Real.exp (t ^ 2 * c) * (1 + t ^ 2 * C₀) / L ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrable_sq_norm_charProd_stopSq hX hc t le_rfl hM) (L ^ 2)).trans
    (integral_sq_norm_charProd_stopSq_le hX hc t hM hC₀))
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦
    pow_le_pow_left₀ hL.le hω 2) (sq_nonneg L)

private lemma mul_div_three_mul_add_one_le {P ε : ℝ} (hP : 0 ≤ P) (hε : 0 < ε) :
    P * (ε / (3 * (P + 1))) ≤ ε / 3 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The integrands `exp (i t Sₙ) - Tₙ exp (-t² σ² / 2)` of the stopped rows tend to `0` in
probability: the row maxima tend to `0`, the sums of squares to `σ²`, and by Markov's inequality the
products `Tₙ`, which are bounded in `L²`, are bounded in probability. -/
private lemma tendstoInMeasure_exp_sub_charProd_mul (hX : IsMartingaleDiffArray μ ℱ k X)
    {C₀ : ℝ} (hM : ∀ n, Integrable (fun ω ↦ rowMax k X n ω ^ 2) μ)
    (hC₀ : ∀ n, ∫ ω, rowMax k X n ω ^ 2 ∂μ ≤ C₀)
    (hmax0 : TendstoInMeasure μ (rowMax k X) atTop 0) (σ2 : ℝ≥0)
    (hsq : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (k n), X n j ω ^ 2) atTop
      fun _ ↦ (σ2 : ℝ)) (t : ℝ) :
    TendstoInMeasure μ (fun n ω ↦
      exp ((∑ j ∈ range (k n), t * stopSq X (σ2 + 1) n j ω : ℝ) * I) -
        charProd (stopSq X (σ2 + 1)) t n (k n) ω * Real.exp (-(t ^ 2 * σ2 / 2))) atTop 0 := by
  set K := Real.exp (t ^ 2 * (σ2 + 1)) * (1 + t ^ 2 * C₀)
  rw [tendstoInMeasure_iff_measureReal_dist] at hmax0 hsq
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le measureReal_nonneg,
    fun ε' hε' ↦ ?_⟩
  -- Choose `L` with `K / L² < ε' / 3`, then `η` and `δ` making the good-event bound below `ε`.
  obtain ⟨L, hL, hL0⟩ := (((tendsto_const_nhds (x := K)).div_atTop
    (tendsto_pow_atTop two_ne_zero)).eventually (gt_mem_nhds (by positivity : 0 < ε' / 3))).and
    (eventually_gt_atTop (0 : ℝ)) |>.exists
  set P := |t| ^ 3 * (σ2 + 1)
  set Q := L * t ^ 2
  set η := min (1 / (|t| + 1)) (ε / (3 * (P + 1)))
  set δ := min 1 (ε / (3 * (Q + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have htη : |t| * η ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg t)).trans ?_
    rw [mul_one_div]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hPη : P * η ≤ ε / 3 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans (mul_div_three_mul_add_one_le (by positivity) hε)
  have hQδ : Q * δ ≤ ε / 3 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans (mul_div_three_mul_add_one_le (by positivity) hε)
  filter_upwards [(hmax0 η hη).eventually (gt_mem_nhds (by positivity : 0 < ε' / 3)),
    (hsq δ hδ).eventually (gt_mem_nhds (by positivity : 0 < ε' / 3))] with n h1 h2
  simp only [Pi.zero_apply] at h1
  refine lt_of_le_of_lt (measureReal_mono (s₂ := {ω | η ≤ dist (rowMax k X n ω) 0} ∪
    {ω | δ ≤ dist (∑ j ∈ range (k n), X n j ω ^ 2) σ2} ∪
    {ω | L ≤ ‖charProd (stopSq X (σ2 + 1)) t n (k n) ω‖}) fun ω hω ↦ ?_) ?_
  · simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.dist_eq, sub_zero,
      abs_of_nonneg (rowMax_nonneg n ω)] at hcon
    have hb := norm_exp_sub_charProd_mul_le_of_good htη (min_le_left _ _) hcon.1.1 hcon.1.2
      hcon.2
    linarith
  · calc _ ≤ μ.real ({ω | η ≤ dist (rowMax k X n ω) 0} ∪
            {ω | δ ≤ dist (∑ j ∈ range (k n), X n j ω ^ 2) σ2}) +
          μ.real {ω | L ≤ ‖charProd (stopSq X (σ2 + 1)) t n (k n) ω‖} :=
        measureReal_union_le _ _
      _ ≤ μ.real {ω | η ≤ dist (rowMax k X n ω) 0} +
          μ.real {ω | δ ≤ dist (∑ j ∈ range (k n), X n j ω ^ 2) σ2} +
          μ.real {ω | L ≤ ‖charProd (stopSq X (σ2 + 1)) t n (k n) ω‖} :=
        by gcongr; exact measureReal_union_le _ _
      _ < ε' := by
        linarith [measureReal_norm_charProd_stopSq_le hX (c := σ2 + 1) (by positivity) t (hM n)
          (hC₀ n) hL0]

/-- **The characteristic functions of the stopped rows converge.** For every real `t`,
`E exp (i t Sₙ) → exp (-t² σ² / 2)` for the row sums `Sₙ` of the array stopped at level `σ² + 1`. -/
private lemma tendsto_integral_exp_stopSq (hX : IsMartingaleDiffArray μ ℱ k X)
    {C₀ : ℝ} (hM : ∀ n, Integrable (fun ω ↦ rowMax k X n ω ^ 2) μ)
    (hC₀ : ∀ n, ∫ ω, rowMax k X n ω ^ 2 ∂μ ≤ C₀)
    (hmax0 : TendstoInMeasure μ (rowMax k X) atTop 0) (σ2 : ℝ≥0)
    (hsq : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (k n), X n j ω ^ 2) atTop
      fun _ ↦ (σ2 : ℝ)) (t : ℝ) :
    Tendsto (fun n ↦ ∫ ω, exp ((∑ j ∈ range (k n), t * stopSq X (σ2 + 1) n j ω : ℝ) * I) ∂μ)
      atTop (𝓝 ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)) := by
  have hc : (0 : ℝ) ≤ σ2 + 1 := by positivity
  have hY := stopSq_isMartingaleDiffArray hX ((σ2 : ℝ) + 1)
  set c₀ : ℂ := ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)
  have hc₀ : ‖c₀‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
      Left.neg_nonpos_iff]
    positivity
  have hE (n : ℕ) := aestronglyMeasurable_exp_sum_mul_I hY t n
  have hEi (n : ℕ) := (integrable_const (1 : ℝ)).mono' (hE n)
    (ae_of_all _ fun ω ↦ (norm_exp_ofReal_mul_I _).le)
  have hT (n : ℕ) := integrable_charProd_stopSq hX hc t (le_refl (k n)) (hM n)
  -- `E [exp (i t Sₙ) - Tₙ c₀] = E exp (i t Sₙ) - c₀`, since `E Tₙ = 1`.
  have hint (n : ℕ) : ∫ ω, (exp ((∑ j ∈ range (k n), t * stopSq X (σ2 + 1) n j ω : ℝ) * I) -
      charProd (stopSq X (σ2 + 1)) t n (k n) ω * c₀) ∂μ =
      ∫ ω, exp ((∑ j ∈ range (k n), t * stopSq X (σ2 + 1) n j ω : ℝ) * I) ∂μ - c₀ := by
    rw [integral_sub (hEi n) ((hT n).mul_const _), integral_mul_const,
      integral_charProd hY t n (fun i hi ↦ integrable_charProd_stopSq hX hc t hi.le (hM n))
        (fun i hi ↦ integrable_smul_charProd_stopSq hX _ t hi), one_mul]
  -- The integrands are bounded in `L²` by `2 + 2 ‖Tₙ‖²`.
  have hbd (n : ℕ) (ω : Ω) := sq_norm_sub_mul_le
    (norm_exp_ofReal_mul_I (∑ j ∈ range (k n), t * stopSq X (σ2 + 1) n j ω)).le
    (charProd (stopSq X (σ2 + 1)) t n (k n) ω) hc₀
  have hT2 (n : ℕ) := integrable_sq_norm_charProd_stopSq hX hc t (le_refl (k n)) (hM n)
  have hbi (n : ℕ) : Integrable
      (fun ω ↦ 2 + 2 * ‖charProd (stopSq X (σ2 + 1)) t n (k n) ω‖ ^ 2) μ :=
    (integrable_const 2).add ((hT2 n).const_mul 2)
  have hmem (n : ℕ) : MemLp (fun ω ↦
      exp ((∑ j ∈ range (k n), t * stopSq X (σ2 + 1) n j ω : ℝ) * I) -
        charProd (stopSq X (σ2 + 1)) t n (k n) ω * c₀) 2 μ := by
    have hm := (hE n).sub ((hT n).aestronglyMeasurable.mul_const c₀)
    refine (memLp_two_iff_integrable_sq_norm hm).2 ((hbi n).mono' (hm.norm.pow 2)
      (ae_of_all _ fun ω ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbd n ω
  have hlim := tendsto_integral_of_integral_norm_sq_le (Eventually.of_forall hmem)
    (B := 2 + 2 * (Real.exp (t ^ 2 * (σ2 + 1)) * (1 + t ^ 2 * C₀)))
    (Eventually.of_forall fun n ↦ (integral_mono ((hmem n).integrable_norm_pow two_ne_zero)
      (hbi n) (hbd n)).trans (by
        rw [integral_add (integrable_const 2) ((hT2 n).const_mul 2), integral_const_mul]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        linarith [integral_sq_norm_charProd_stopSq_le hX hc t (hM n) (hC₀ n)]))
    (tendstoInMeasure_exp_sub_charProd_mul hX hM hC₀ hmax0 σ2 hsq t)
  simp only [hint, Pi.zero_apply, integral_zero] at hlim
  simpa using hlim.add_const c₀

end Limit

/-! ### McLeish's theorem -/

/-- **McLeish's central limit theorem.** Let `X` be a martingale difference array on a probability
space `(Ω, μ)`, with row lengths `k` and row filtrations `ℱ`. Suppose that the row maxima
`maxⱼ |X n j|` are bounded in `L²` and tend to `0` in probability, and that the sums of squares
`∑ⱼ (X n j) ^ 2` tend in probability to a constant `σ² ≥ 0`. Then the row sums `∑ⱼ X n j` converge
in law to any random variable `Z` with law `N(0, σ²)`. The filtrations of different rows need not
be related; for `σ² = 0` the limit law is the Dirac mass at `0`. -/
theorem tendstoInDistribution_sum_of_sum_sq [IsProbabilityMeasure μ]
    (hX : IsMartingaleDiffArray μ ℱ k X)
    (hmax : ∃ C : ℝ≥0, ∀ n,
      ∫⁻ ω, (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C)
    (hmax0 : TendstoInMeasure μ
      (fun n ω ↦ (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ)) atTop 0)
    (σ2 : ℝ≥0)
    (hsq : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (k n), X n j ω ^ 2) atTop
      (fun _ ↦ (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) μ') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ range (k n), X n j ω) atTop Z (fun _ ↦ μ) μ' := by
  obtain ⟨C₀, hC₀⟩ := hmax
  have hM (n : ℕ) := integrable_rowMax_sq hX (hC₀ n)
  have hY := stopSq_isMartingaleDiffArray hX ((σ2 : ℝ) + 1)
  rw [← rowMax_eq] at hmax0
  -- The row sums of the array stopped at level `σ² + 1` converge in law.
  have hYZ : TendstoInDistribution (fun n ω ↦ ∑ j ∈ range (k n), stopSq X (σ2 + 1) n j ω)
      atTop Z (fun _ ↦ μ) μ' := by
    refine TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ (hY.measurable_sum_range n).aemeasurable) hZ.aemeasurable fun t ↦ ?_
    rw [hZ.map_eq, charFun_gaussianReal]
    convert tendsto_integral_exp_stopSq hX (fun n ↦ (hM n).1) (fun n ↦ (hM n).2) hmax0 σ2 hsq t
      using 1
    · ext n
      rw [charFun_apply_real, integral_map (hY.measurable_sum_range n).aemeasurable (by fun_prop)]
      simp_rw [← mul_sum, ofReal_mul]
    · push_cast
      ring_nf
  -- The stopped and the original row sums differ only where the sum of squares exceeds `σ² + 1`.
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z hYZ ?_ fun n ↦
    (hX.measurable_sum_range n).aemeasurable
  rw [tendstoInMeasure_iff_dist] at hsq ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsq 1 one_pos)
    (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
  by_contra h
  simp only [Set.mem_ofPred_eq, not_le, Real.dist_eq] at h hω
  have hVc : ∑ j ∈ range (k n), X n j ω ^ 2 ≤ σ2 + 1 := by linarith [(abs_lt.1 h).2]
  have h0 : ∑ j ∈ range (k n), X n j ω - ∑ j ∈ range (k n), stopSq X (σ2 + 1) n j ω = 0 :=
    sub_eq_zero.2 (sum_congr rfl fun j hj ↦ (stopSq_eq hVc (mem_range.1 hj)).symm)
  simp only [Pi.sub_apply, Pi.zero_apply, h0, sub_zero, abs_zero] at hω
  exact hε.not_ge hω

/-! ### Weighted, stopped and truncated rows -/

/-- **McLeish's theorem for weighted rows.** Let `X` satisfy the conditions of McLeish's theorem on
the row maxima, and let `H n j` be weights measurable for the previous σ-algebra `ℱ n j` and
bounded by a constant. If the sums of squares `∑ⱼ (H n j * X n j) ^ 2` tend in probability to
`σ² ≥ 0`, then `∑ⱼ H n j * X n j` converges in law to any random variable `Z` with law `N(0, σ²)`.
The sums of squares of `X` itself need not converge. -/
theorem tendstoInDistribution_sum_mul_of_sum_sq [IsProbabilityMeasure μ]
    (hX : IsMartingaleDiffArray μ ℱ k X)
    (hmax : ∃ C : ℝ≥0, ∀ n,
      ∫⁻ ω, (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C)
    (hmax0 : TendstoInMeasure μ
      (fun n ω ↦ (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ)) atTop 0)
    {H : ℕ → ℕ → Ω → ℝ} (hH : ∀ ⦃n j : ℕ⦄, j < k n → StronglyMeasurable[ℱ n j] (H n j))
    {M : ℝ≥0} (hHM : ∀ ⦃n j : ℕ⦄, j < k n → ∀ᵐ ω ∂μ, ‖H n j ω‖₊ ≤ M) (σ2 : ℝ≥0)
    (hsq : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (k n), (H n j ω * X n j ω) ^ 2) atTop
      (fun _ ↦ (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) μ') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ range (k n), H n j ω * X n j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  have hle (n : ℕ) : ∀ᵐ ω ∂μ, (((range (k n)).sup fun j ↦ ‖H n j ω * X n j ω‖₊ : ℝ≥0) : ℝ) ≤
      M * ((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) := by
    filter_upwards [(Finset.eventually_all (range (k n))).2 fun j hj ↦ hHM (mem_range.1 hj)]
      with ω hω
    rw [← NNReal.coe_mul, NNReal.coe_le_coe]
    refine Finset.sup_le fun j hj ↦ ?_
    rw [nnNorm_mul]
    exact mul_le_mul' (hω j hj) (Finset.le_sup (f := fun j ↦ ‖X n j ω‖₊) hj)
  obtain ⟨C, hC⟩ := hmax
  refine (hX.mul_left hH fun n j hj ↦ ?_).tendstoInDistribution_sum_of_sum_sq
    ⟨M ^ 2 * C, fun n ↦ ?_⟩ ?_ σ2 hsq hZ
  · exact (hX.integrable hj).bdd_mul (c := M)
      ((hH hj).mono ((ℱ n).le j)).aestronglyMeasurable (hHM hj)
  · calc ∫⁻ ω, (((range (k n)).sup fun j ↦ ‖H n j ω * X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ
        ≤ ∫⁻ ω, (M : ℝ≥0∞) ^ 2 *
            (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ := by
          refine lintegral_mono_ae ((hle n).mono fun ω hω ↦ ?_)
          rw [← mul_pow]
          exact pow_le_pow_left (by exact_mod_cast hω) 2
      _ ≤ (M ^ 2 * C : ℝ≥0) := by
          rw [lintegral_const_mul' _ _ (by simp), ENNReal.coe_mul, ENNReal.coe_pow]
          exact mul_le_mul_right (hC n) _
  · have h : TendstoInMeasure μ (fun n ω ↦
        (M : ℝ) * ((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0)) atTop fun _ ↦ 0 := by
      simpa using hmax0.const_smul (M : ℝ)
    refine tendstoInProbability_iff_tendstoInMeasure.1 <|
      (tendstoInProbability_iff_tendstoInMeasure.2 h).of_dist_le (a := (0 : ℝ))
        (.of_forall fun n ↦ ?_)
    filter_upwards [hle n] with ω hω
    rwa [dist_zero_right, dist_zero_right, Real.norm_of_nonneg (NNReal.coe_nonneg _),
      Real.norm_of_nonneg (by positivity)]

/-- **McLeish's theorem between stopping times.** Let `X` satisfy the conditions of McLeish's
theorem on the row maxima, and let `ρ n` and `τ n ≤ k n` be stopping times of the row filtrations.
If the sums of squares over `ρ n ≤ j < τ n` tend in probability to `σ² ≥ 0`, then the sums of the
entries over `ρ n ≤ j < τ n` converge in law to any random variable `Z` with law `N(0, σ²)`. The
sums are empty where `τ n ≤ ρ n`. -/
theorem tendstoInDistribution_sum_Ico_of_sum_sq [IsProbabilityMeasure μ]
    (hX : IsMartingaleDiffArray μ ℱ k X)
    (hmax : ∃ C : ℝ≥0, ∀ n,
      ∫⁻ ω, (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C)
    (hmax0 : TendstoInMeasure μ
      (fun n ω ↦ (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ)) atTop 0)
    {ρ τ : ℕ → Ω → ℕ} (hρ : ∀ n, IsStoppingTime (ℱ n) fun ω ↦ (ρ n ω : WithTop ℕ))
    (hτ : ∀ n, IsStoppingTime (ℱ n) fun ω ↦ (τ n ω : WithTop ℕ)) (hτk : ∀ n ω, τ n ω ≤ k n)
    (σ2 : ℝ≥0)
    (hsq : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ Ico (ρ n ω) (τ n ω), X n j ω ^ 2) atTop
      (fun _ ↦ (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) μ') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Ico (ρ n ω) (τ n ω), X n j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  classical
  -- The entry `j` is kept on an event of the previous σ-algebra.
  let A (n j : ℕ) : Set Ω := {ω | ρ n ω ≤ j ∧ j < τ n ω}
  have hA (n j : ℕ) : MeasurableSet[ℱ n j] (A n j) := by
    simpa [A, Set.ofPred_and, Set.compl_ofPred] using (hρ n j).inter (hτ n j).compl
  have hsum (n : ℕ) (ω : Ω) (f : ℕ → ℝ) :
      ∑ j ∈ range (k n), (A n j).indicator 1 ω * f j = ∑ j ∈ Ico (ρ n ω) (τ n ω), f j := by
    simp only [Set.indicator_apply, Pi.one_apply, ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext j
    simpa [A] using fun _ h ↦ h.trans_le (hτk n ω)
  have hsumsq (n : ℕ) (ω : Ω) : ∑ j ∈ range (k n), ((A n j).indicator 1 ω * X n j ω) ^ 2 =
      ∑ j ∈ Ico (ρ n ω) (τ n ω), X n j ω ^ 2 := by
    rw [← hsum]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : ω ∈ A n j <;> simp [h]
  have h := hX.tendstoInDistribution_sum_mul_of_sum_sq hmax hmax0
    (H := fun n j ↦ (A n j).indicator 1) (M := 1)
    (fun n j _ ↦ stronglyMeasurable_one.indicator (hA n j))
    (fun n j _ ↦ ae_of_all _ fun ω ↦ by by_cases h : ω ∈ A n j <;> simp [h]) σ2
    (by simpa only [hsumsq] using hsq) hZ
  simpa only [hsum] using h

/-- **McLeish's theorem between stopping times, with variance `0`.** Let `X` satisfy the conditions
of McLeish's theorem on the row maxima, for a finite measure, and let `ρ n` and `τ n ≤ k n` be
stopping times of the row filtrations. If the sums of squares over `ρ n ≤ j < τ n` tend to `0` in
measure, so do the sums of the entries over `ρ n ≤ j < τ n`. -/
theorem tendstoInMeasure_sum_Ico_of_sum_sq [IsFiniteMeasure μ]
    (hX : IsMartingaleDiffArray μ ℱ k X)
    (hmax : ∃ C : ℝ≥0, ∀ n,
      ∫⁻ ω, (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C)
    (hmax0 : TendstoInMeasure μ
      (fun n ω ↦ (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ)) atTop 0)
    {ρ τ : ℕ → Ω → ℕ} (hρ : ∀ n, IsStoppingTime (ℱ n) fun ω ↦ (ρ n ω : WithTop ℕ))
    (hτ : ∀ n, IsStoppingTime (ℱ n) fun ω ↦ (τ n ω : WithTop ℕ)) (hτk : ∀ n ω, τ n ω ≤ k n)
    (hsq : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ Ico (ρ n ω) (τ n ω), X n j ω ^ 2) atTop
      fun _ ↦ 0) :
    TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ Ico (ρ n ω) (τ n ω), X n j ω) atTop fun _ ↦ 0 := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · exact fun ε _ ↦ by simp
  -- Normalise the measure to a probability measure `P`.
  obtain ⟨C, hC⟩ := hmax
  have hc : (μ .univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (NeZero.ne _)
  set P := (μ .univ)⁻¹ • μ
  have hP : IsProbabilityMeasure P := isProbabilityMeasureSMul
  have hPμ : P ≪ μ := Measure.smul_absolutelyContinuous
  have hμP : μ ≪ P := Measure.absolutelyContinuous_smul (by simp)
  have hlaw : HasLaw id (gaussianReal 0 0) (.dirac 0) := by
    rw [gaussianReal_zero_var]
    exact HasLaw.id
  -- Convergence in law to the Dirac mass at `0` is convergence in probability to `0`.
  have h := (hX.smul_measure hc).tendstoInDistribution_sum_Ico_of_sum_sq
    ⟨(μ .univ)⁻¹.toNNReal * C, fun n ↦ ?_⟩ (hmax0.mono_ac hPμ) hρ hτ hτk 0
    (by simpa using hsq.mono_ac hPμ) hlaw
  · exact (tendstoInProbability_iff_tendstoInMeasure.1
      (tendstoInOuterDistribution_dirac_iff.1 h.tendstoInOuterDistribution)).mono_ac hμP
  rw [lintegral_smul_measure, ENNReal.coe_mul, ENNReal.coe_toNNReal hc, smul_eq_mul]
  exact mul_le_mul_right (hC n) _

/-- **McLeish's theorem for several truncations of the rows.** Let `X` satisfy the conditions of
McLeish's theorem on the row maxima, and let `r n i ≤ k n` be row lengths indexed by a finite set
`s`. If the sums of squares over `j < min (r n i) (r n i')` tend in probability to constants
`V i i'`, then every linear combination `∑ i ∈ s, a i * ∑_{j < r n i} X n j` of the truncated row
sums converges in law to any random variable `Z` with the centred Gaussian law of variance
`∑ i, i' ∈ s, a i * a i' * V i i'`, which is nonnegative. By the Cramér–Wold theorem this is the
joint convergence of the truncated row sums. -/
theorem tendstoInDistribution_sum_mul_sum_range_of_sum_sq [IsProbabilityMeasure μ]
    (hX : IsMartingaleDiffArray μ ℱ k X)
    (hmax : ∃ C : ℝ≥0, ∀ n,
      ∫⁻ ω, (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C)
    (hmax0 : TendstoInMeasure μ
      (fun n ω ↦ (((range (k n)).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ)) atTop 0)
    {κ : Type*} (s : Finset κ) {r : ℕ → κ → ℕ} (hr : ∀ n, ∀ i ∈ s, r n i ≤ k n) (a : κ → ℝ)
    {V : κ → κ → ℝ} (hsq : ∀ i ∈ s, ∀ i' ∈ s, TendstoInMeasure μ
      (fun n ω ↦ ∑ j ∈ range (min (r n i) (r n i')), X n j ω ^ 2) atTop fun _ ↦ V i i')
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (∑ i ∈ s, ∑ i' ∈ s, a i * a i' * V i i').toNNReal) μ') :
    TendstoInDistribution (fun n ω ↦ ∑ i ∈ s, a i * ∑ j ∈ range (r n i), X n j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  -- The linear combination is the sum of the row with deterministic weights `H n j`.
  let H (n j : ℕ) : ℝ := ∑ i ∈ s, if j < r n i then a i else 0
  have hsumsq (n : ℕ) (ω : Ω) : ∑ j ∈ range (k n), (H n j * X n j ω) ^ 2 =
      ∑ i ∈ s, ∑ i' ∈ s, a i * a i' * ∑ j ∈ range (min (r n i) (r n i')), X n j ω ^ 2 := by
    simp only [mul_pow, H, ← sq,
      sum_sum_mul_sum_range_min_eq s s a a fun i hi _ _ ↦ (min_le_left _ _).trans (hr n i hi)]
  have hlim : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range (k n), (H n j * X n j ω) ^ 2) atTop
      fun _ ↦ ∑ i ∈ s, ∑ i' ∈ s, a i * a i' * V i i' := by
    simp only [hsumsq]
    exact .finset_sum s fun i hi ↦ .finset_sum s fun i' hi' ↦
      (hsq i hi i' hi').const_smul (a i * a i')
  -- The limit of the sums of squares is nonnegative.
  have hnn : 0 ≤ ∑ i ∈ s, ∑ i' ∈ s, a i * a i' * V i i' := by
    obtain ⟨φ, -, hφ⟩ := hlim.exists_seq_tendsto_ae
    obtain ⟨ω, hω⟩ := hφ.exists
    exact ge_of_tendsto' hω fun n ↦ sum_nonneg fun j _ ↦ sq_nonneg _
  simp only [fun n ω ↦ sum_mul_sum_range_eq s a (hr n) (X n · ω)]
  refine hX.tendstoInDistribution_sum_mul_of_sum_sq hmax hmax0 (H := fun n j _ ↦ H n j)
    (fun _ _ _ ↦ stronglyMeasurable_const) (M := ∑ i ∈ s, ‖a i‖₊)
    (fun n j _ ↦ ae_of_all _ fun _ ↦ ?_) _ (by rwa [Real.coe_toNNReal _ hnn]) hZ
  refine (nnNorm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  split_ifs <;> simp

end IsMartingaleDiffArray

/-! ### The condition on the row maxima for normalized sequences -/

/-- If `E[(Y j) ^ 2] ≤ v` for every `j < k`, with `k ≤ n T`, the maximum of `|Y j| / √n` over
`j < k` has second moment at most `T v`. So the row maxima of the array `Y j / √n`, with row lengths
at most `n T`, are bounded in `L²` when the `Y j` are, as McLeish's theorem requires. -/
theorem lintegral_sq_sup_nnnorm_inv_sqrt_mul_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ} {n k : ℕ} (hY : ∀ j < k, MemLp (Y j) 2 μ) {v : ℝ≥0}
    (hv : ∀ j < k, ∫ ω, Y j ω ^ 2 ∂μ ≤ v) {T : ℝ≥0} (hk : k ≤ n * T) :
    ∫⁻ ω, (((range k).sup fun j ↦ ‖(√n)⁻¹ * Y j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ (T * v : ℝ≥0) := by
  have hX (j : ℕ) (hj : j < k) : MemLp (fun ω ↦ (√n)⁻¹ * Y j ω) 2 μ := (hY j hj).const_mul _
  have hvX (j : ℕ) (hj : j < k) :
      ∫⁻ ω, (‖(√n)⁻¹ * Y j ω‖₊ : ℝ≥0∞) ^ 2 ∂μ ≤ ((n : ℝ≥0)⁻¹ * v : ℝ≥0) := by
    have h : ∫ ω, ‖(√n)⁻¹ * Y j ω‖ ^ 2 ∂μ ≤ ((n : ℝ≥0)⁻¹ * v : ℝ≥0) := by
      simp only [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg n), integral_const_mul]
      push_cast
      gcongr
      exact hv j hj
    simpa only [← eNorm_eq_nnNorm, ← (hX j hj).ofReal_integral_norm_sq_eq_lintegral_enorm] using
      ENNReal.ofReal_le_of_le_toReal h
  have hkv : (k : ℝ≥0) * ((n : ℝ≥0)⁻¹ * v) ≤ T * v := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    calc (k : ℝ≥0) * ((n : ℝ≥0)⁻¹ * v) ≤ (n * T) * ((n : ℝ≥0)⁻¹ * v) := by gcongr
      _ = T * v := by field_simp
  calc _ ≤ ∑ j ∈ range k, ∫⁻ ω, (‖(√n)⁻¹ * Y j ω‖₊ : ℝ≥0∞) ^ 2 ∂μ :=
        lintegral_finsetSup_pow_le _ (fun j hj ↦
          (hX j (mem_range.1 hj)).aestronglyMeasurable.aemeasurable.nnNorm) two_ne_zero
    _ ≤ ∑ _j ∈ range k, (((n : ℝ≥0)⁻¹ * v : ℝ≥0) : ℝ≥0∞) :=
        sum_le_sum fun j hj ↦ hvX j (mem_range.1 hj)
    _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        exact_mod_cast hkv

end MeasureTheory

end TauCeti
