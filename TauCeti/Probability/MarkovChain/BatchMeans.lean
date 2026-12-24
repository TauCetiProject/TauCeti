/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.Process.BlockAverage.Basic
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.Probability.CentralLimitTheorem.Gordin
import TauCeti.Probability.MarkovChain.RatioLimit
import TauCeti.Probability.Martingale.Difference.Batch
import TauCeti.Probability.Martingale.Difference.Series

/-!
# Batch means: a consistent estimator of the asymptotic variance

Cut the first `a b` states of a path `ω` of a Markov chain into `a` consecutive batches of length
`b`, and let `Y k` be the mean of `f` over the `k`-th batch. The batch-means estimator
`TauCeti.Probability.batchMeansVariance f a b ω` is `b` times the sample variance of
`Y 0, …, Y (a - 1)`. For a finite irreducible chain it converges in probability to the asymptotic
variance `σ²(f)` of the central limit theorem when both `a → ∞` and `b → ∞`, from every initial law
and without aperiodicity. No relation between the growth of `a` and of `b` is needed.

## The proof

Let `g` solve the Poisson equation `g - P g = f - E_π f`. The centred sum of `f` over a batch is
the sum of the martingale differences `D j = g (X (j + 1)) - (P g) (X j)` of the batch plus a
boundary term bounded by a constant. With `n = a b`, the following differences tend to `0` in mean
square, each with its own rate:

* the mean per step of the squared centred batch sums, minus the same for the `D j`: `O(1 / b)`;
* the latter, minus `n⁻¹ Σ_{j < n} (D j) ^ 2`: `O(1 / a)`, by
  `TauCeti.MeasureTheory.integral_sq_sum_sq_sum_sub_sum_sq_le`;
* the latter, minus `n⁻¹ Σ_{j < n} Var[g; κ (X j)]`, the mean of the conditional means: `O(1 / n)`.

By the ergodic theorem the last mean tends to `∫ Var[g; κ x] dπ = σ²(f)`. The estimator differs from
the first quantity by the factor `a / (a - 1)` and by the square of the centred sum over all `n`
steps divided by `a n`, whose mean is `O(1 / a)`.

## Main definitions

* `TauCeti.Probability.batchMeansVariance`: the batch-means estimator.

## Main results

* `TauCeti.Probability.batchMeansVariance_eq_div_mul_sum`: its explicit formula.
* `TauCeti.Probability.batchMeansVariance_nonneg`: it is nonnegative.
* `TauCeti.Probability.batchMeansVariance_eq_mul_sub`: its formula in terms of the centred batch
  sums.
* `TauCeti.Probability.tendstoInMeasure_batchMeansVariance`: its consistency.

## References

* J. M. Flegal, G. L. Jones, *Batch means and spectral variance estimators in Markov chain Monte
  Carlo*, Annals of Statistics 38 (2010), 1034–1070, arXiv:0811.1729, Section 3, (6), for the
  estimator. Strong consistency is shown there and in the references given there for geometrically
  ergodic chains under growth conditions on `b`; here the chain is finite, only `a → ∞` and `b → ∞`
  is assumed, and the convergence is in probability.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace TauCeti.Probability

variable {S : Type*}

/-- The **batch-means estimator** of the asymptotic variance of `f` with `a` batches of length `b`,
read from the path `ω`: `b` times the sample variance of the `a` batch means
`Y k = b⁻¹ Σ_{i < b} f (ω (k b + i))`. It is `0` for `a ≤ 1` and for `b = 0`. -/
def batchMeansVariance (f : S → ℝ) (a b : ℕ) (ω : ℕ → S) : ℝ :=
  b * sampleVariance fun k : Fin a ↦
    blockAverage (fun j ω ↦ f (ω j)) (fun i : Fin b ↦ k * b + i) ω

/-- The batch-means estimator is `b` times the sample variance of the batch means. -/
theorem batchMeansVariance_def (f : S → ℝ) (a b : ℕ) (ω : ℕ → S) :
    batchMeansVariance f a b ω = b * sampleVariance fun k : Fin a ↦
      blockAverage (fun j ω ↦ f (ω j)) (fun i : Fin b ↦ k * b + i) ω := (rfl)

/-- The explicit form of the batch-means estimator: with the batch means
`Y k = (Σ_{i < b} f (ω (k b + i))) / b` it is
`b / (a - 1) Σ_{k < a} (Y k - (Σ_{l < a} Y l) / a) ^ 2`. -/
theorem batchMeansVariance_eq_div_mul_sum (f : S → ℝ) (a b : ℕ) (ω : ℕ → S) :
    batchMeansVariance f a b ω = (b : ℝ) / ((a : ℝ) - 1) * ∑ k ∈ range a,
      ((∑ i ∈ range b, f (ω (k * b + i))) / b -
        (∑ l ∈ range a, (∑ i ∈ range b, f (ω (l * b + i))) / b) / a) ^ 2 := by
  simp only [batchMeansVariance_def, sampleVariance_def, finiteMean_eq_inv_smul_sum,
    blockAverage_apply_eq_smul_sum ℝ, Fintype.card_fin, smul_eq_mul, Finset.sum_range]
  simp only [div_eq_inv_mul, mul_assoc, mul_left_comm (b : ℝ)]

/-- The batch-means estimator is nonnegative. -/
theorem batchMeansVariance_nonneg (f : S → ℝ) (a b : ℕ) (ω : ℕ → S) :
    0 ≤ batchMeansVariance f a b ω :=
  mul_nonneg b.cast_nonneg (sampleVariance_nonneg _)

/-- The batch-means estimator with at most one batch is `0`. -/
theorem batchMeansVariance_of_le_one (f : S → ℝ) {a : ℕ} (ha : a ≤ 1) (b : ℕ) (ω : ℕ → S) :
    batchMeansVariance f a b ω = 0 := by
  have : Subsingleton (Fin a) := Fin.subsingleton_iff_le_one.2 ha
  rw [batchMeansVariance_def, sampleVariance_of_subsingleton, mul_zero]

/-- The batch-means estimator with batches of length `0` is `0`. -/
@[simp]
theorem batchMeansVariance_zero_right (f : S → ℝ) (a : ℕ) (ω : ℕ → S) :
    batchMeansVariance f a 0 ω = 0 := by
  rw [batchMeansVariance_def, Nat.cast_zero, zero_mul]

/-- The batch-means estimator through the batch sums `B k = Σ_{i < b} (f (ω (b k + i)) - m)` centred
at any `m`: it is `a / (a - 1)` times
`(b a)⁻¹ Σ_{k < a} (B k) ^ 2 - (Σ_{k < a} B k) ^ 2 / (b a²)`. -/
theorem batchMeansVariance_eq_mul_sub (f : S → ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (m : ℝ) (ω : ℕ → S) :
    batchMeansVariance f a b ω = (a : ℝ) / (a - 1) *
      ((∑ k ∈ range a, (∑ i ∈ range b, (f (ω (b * k + i)) - m)) ^ 2) / (b * a : ℕ) -
        (∑ j ∈ range (b * a), (f (ω j) - m)) ^ 2 / (b * a ^ 2)) := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have ha' : (a : ℝ) ≠ 0 := by positivity
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have hY (k : ℕ) : blockAverage (fun j ω ↦ f (ω j)) (fun i : Fin b ↦ k * b + i) ω - m =
      (∑ i ∈ range b, (f (ω (b * k + i)) - m)) / b := by
    rw [blockAverage_apply_eq_smul_sum ℝ, sum_sub_distrib, Finset.sum_range]
    simp only [sum_const, card_range, nsmul_eq_mul, smul_eq_mul, mul_comm b k]
    field_simp
  rw [batchMeansVariance_def, sampleVariance_def, sum_sub_finiteMean_sq _ m,
    ← finiteMean_sub_const, finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  simp only [hY]
  rw [← Finset.sum_range fun k ↦ ((∑ i ∈ range b, (f (ω (b * k + i)) - m)) / b) ^ 2,
    ← Finset.sum_range fun k ↦ (∑ i ∈ range b, (f (ω (b * k + i)) - m)) / b,
    sum_range_mul_eq_sum_sum]
  simp only [div_pow, ← sum_div, smul_eq_mul, Nat.cast_mul]
  field_simp

/-! ### Consistency -/

section Consistency

/-- Convergence in measure of `X m / c m` to `0` from a bound on the second moments of the `X m`. -/
private theorem tendstoInMeasure_div_of_integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {c u : ℕ → ℝ} (hX : ∀ m, MemLp (X m) ⊤ μ)
    (hle : ∀ᶠ m in atTop, ∫ ω, X m ω ^ 2 ∂μ ≤ u m)
    (hu : Tendsto (fun m ↦ u m / c m ^ 2) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun m ω ↦ X m ω / c m) atTop fun _ ↦ 0 := by
  have hX' (m : ℕ) : Integrable (fun ω ↦ X m ω ^ 2) μ :=
    ((hX m).mono_exponent (p := 2) le_top).integrable_sq
  refine tendstoInMeasure_of_tendsto_integral_norm_sq
    (.of_forall fun m ↦ by simpa [div_pow] using (hX' m).div_const _) ?_
  simp only [sub_zero, Real.norm_eq_abs, sq_abs, div_pow, integral_div]
  refine squeeze_zero' (.of_forall fun m ↦ by positivity) (hle.mono fun m hm ↦ ?_) hu
  exact div_le_div_of_nonneg_right hm (sq_nonneg _)

variable [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] {κ : Kernel S S}

omit [Fintype S] in
/-- Every function of two coordinates of the path is bounded. -/
private theorem memLp_top_comp_eval_eval [Finite S] (F : S → S → ℝ) (i j : ℕ)
    (μ : Measure (ℕ → S)) :
    MemLp (fun ω : ℕ → S ↦ F (ω i) (ω j)) ⊤ μ := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : S × S ↦ ‖F p.1 p.2‖
  have hF : Measurable (Function.uncurry F ∘ fun ω : ℕ → S ↦ (ω i, ω j)) :=
    (measurable_of_finite _).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  exact memLp_top_of_bound (f := fun ω : ℕ → S ↦ F (ω i) (ω j)) hF.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ hC (ω i, ω j))

omit [Fintype S] in
/-- A function of the states at the times `j` and `j + 1` is known at time `j + 1`. -/
private theorem stronglyMeasurable_piLE_succ [Finite S] (F : S → S → ℝ) (j : ℕ) :
    StronglyMeasurable[Filtration.piLE (j + 1)] fun ω : ℕ → S ↦ F (ω j) (ω (j + 1)) := by
  have hF : Measurable[Filtration.piLE (j + 1)]
      (Function.uncurry F ∘ fun ω : ℕ → S ↦ (ω j, ω (j + 1))) :=
    (measurable_of_finite _).comp
      (((Filtration.adapted_piLE j).mono (Filtration.piLE.mono j.le_succ) le_rfl).prodMk
        (Filtration.adapted_piLE (j + 1)))
  exact hF.stronglyMeasurable

omit [Fintype S] [MeasurableSingletonClass S] in
/-- The square of a bounded random variable is bounded. -/
private theorem memLp_top_sq {μ : Measure (ℕ → S)} {X : (ℕ → S) → ℝ} (hX : MemLp X ⊤ μ) :
    MemLp (fun ω ↦ X ω ^ 2) ⊤ μ := by
  simp only [sq]
  exact hX.mul (r := ⊤) hX

/-- The martingale difference `g (X (j + 1)) - (P g) (X j)`. -/
private def increment (κ : Kernel S S) (g : S → ℝ) (j : ℕ) (ω : ℕ → S) : ℝ :=
  g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j)

variable {f g : S → ℝ} {C K m : ℝ}

private theorem memLp_top_increment (g : S → ℝ) (j : ℕ) (μ : Measure (ℕ → S)) :
    MemLp (increment κ g j) ⊤ μ :=
  memLp_top_comp_eval_eval (fun x y ↦ g y - (κ.transitionMatrix *ᵥ g) x) j (j + 1) μ

private theorem stronglyMeasurable_increment (g : S → ℝ) (j : ℕ) :
    StronglyMeasurable[Filtration.piLE (j + 1)] (increment κ g j) :=
  stronglyMeasurable_piLE_succ (fun x y ↦ g y - (κ.transitionMatrix *ᵥ g) x) j

private theorem memLp_top_sum_increment (g : S → ℝ) (B n : ℕ) (μ : Measure (ℕ → S)) :
    MemLp (fun ω ↦ ∑ i ∈ range n, increment κ g (B + i) ω) ⊤ μ :=
  memLp_finsetSum _ fun i _ ↦ memLp_top_increment g (B + i) μ

/-- The sum of the squared centred batch sums of `f`. -/
private def sumSqBatch (f : S → ℝ) (m : ℝ) (a b : ℕ) (ω : ℕ → S) : ℝ :=
  ∑ k ∈ range a, (∑ i ∈ range b, (f (ω (b * k + i)) - m)) ^ 2

/-- The sum of the squared batch sums of the martingale differences. -/
private def sumSqBatchIncrement (κ : Kernel S S) (g : S → ℝ) (a b : ℕ) (ω : ℕ → S) : ℝ :=
  ∑ k ∈ range a, (∑ i ∈ range b, increment κ g (b * k + i) ω) ^ 2

omit [Fintype S] in
private theorem memLp_top_sumSqBatch [Finite S] (f : S → ℝ) (m : ℝ) (a b : ℕ)
    (μ : Measure (ℕ → S)) :
    MemLp (sumSqBatch f m a b) ⊤ μ :=
  memLp_finsetSum _ fun k _ ↦ memLp_top_sq (memLp_finsetSum _ fun i _ ↦
    memLp_top_comp_eval_eval (fun x _ ↦ f x - m) (b * k + i) (b * k + i) μ)

private theorem memLp_top_sumSqBatchIncrement (g : S → ℝ) (a b : ℕ) (μ : Measure (ℕ → S)) :
    MemLp (sumSqBatchIncrement κ g a b) ⊤ μ :=
  memLp_finsetSum _ fun _ _ ↦ memLp_top_sq (memLp_top_sum_increment g _ _ μ)

variable [IsMarkovKernel κ] {ν : Measure S} [IsProbabilityMeasure ν]

/-- The second moment of a sum of `n` consecutive martingale differences bounded by `C` is at most
`n C²`. -/
private theorem integral_sq_sum_increment_le (hD : ∀ x y, |g y - (κ.transitionMatrix *ᵥ g) x| ≤ C)
    (B n : ℕ) :
    ∫ ω, (∑ i ∈ range n, increment κ g (B + i) ω) ^ 2 ∂markovChainLaw ν κ ≤ n * C ^ 2 := by
  rw [TauCeti.MeasureTheory.integral_sq_sum_range_of_condExp_eq_zero
    (Y := fun i ↦ increment κ g (B + i))
    (ℱ := ⟨fun i ↦ Filtration.piLE (B + i), fun _ _ h ↦ Filtration.piLE.mono (by gcongr),
      fun _ ↦ Filtration.piLE.le _⟩)
    (fun i ↦ stronglyMeasurable_increment g _)
    (fun i ↦ (memLp_top_increment g _ _).mono_exponent le_top)
    (fun i ↦ Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw κ ν g _)]
  refine (sum_le_sum fun i _ ↦ integral_mono (g := fun _ ↦ C ^ 2)
    ((memLp_top_increment g _ _).mono_exponent le_top).integrable_sq (integrable_const _) fun ω ↦
      sq_le_sq' (abs_le.1 (hD _ _)).1 (abs_le.1 (hD _ _)).2).trans_eq (by simp)

/-- Replacing the centred batch sums of `f` by those of the martingale differences changes the sum
of the `a` squares by a random variable of second moment at most `10 a² b C⁴`. -/
private theorem integral_sq_sumSqBatch_sub_le
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m)
    (hD : ∀ x y, |g y - (κ.transitionMatrix *ᵥ g) x| ≤ C) (hgC : ∀ x y, |g x - g y| ≤ C)
    (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ∫ ω, (sumSqBatch f m a b ω - sumSqBatchIncrement κ g a b ω) ^ 2 ∂markovChainLaw ν κ ≤
      10 * a ^ 2 * b * C ^ 4 := by
  have hpt (ω : ℕ → S) : (sumSqBatch f m a b ω - sumSqBatchIncrement κ g a b ω) ^ 2 ≤
      a * ∑ k ∈ range a,
        (8 * C ^ 2 * (∑ i ∈ range b, increment κ g (b * k + i) ω) ^ 2 + 2 * C ^ 4) := by
    simp only [sumSqBatch, sumSqBatchIncrement, ← sum_sub_distrib]
    refine (sq_sum_le_card_mul_sum_sq (s := range a)).trans ?_
    rw [card_range]
    gcongr with k _
    rw [κ.sum_range_sub_eq_of_poisson hg (fun i ↦ ω (b * k + i)) b]
    change ((∑ i ∈ range b, increment κ g (b * k + i) ω +
      (g (ω (b * k)) - g (ω (b * k + b)))) ^ 2 - _) ^ 2 ≤ _
    set M := ∑ i ∈ range b, increment κ g (b * k + i) ω
    set r := g (ω (b * k)) - g (ω (b * k + b))
    have hr : r ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.1 (hgC _ _)).1 (abs_le.1 (hgC _ _)).2
    calc ((M + r) ^ 2 - M ^ 2) ^ 2 = r ^ 2 * (2 * M + r) ^ 2 := by ring
      _ ≤ C ^ 2 * (8 * M ^ 2 + 2 * C ^ 2) := by
          gcongr
          nlinarith [sq_nonneg (2 * M - r)]
      _ = _ := by ring
  have hint (k : ℕ) : Integrable
      (fun ω ↦ 8 * C ^ 2 * (∑ i ∈ range b, increment κ g (b * k + i) ω) ^ 2)
      (markovChainLaw ν κ) :=
    ((memLp_top_sum_increment g _ _ _).mono_exponent le_top).integrable_sq.const_mul _
  have hdiff := (memLp_top_sumSqBatch f m a b (markovChainLaw ν κ)).sub
    (memLp_top_sumSqBatchIncrement (κ := κ) g a b _)
  refine (integral_mono (hdiff.mono_exponent le_top).integrable_sq ((integrable_finsetSum _
    fun k _ ↦ (hint k).add (integrable_const _)).const_mul _) hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hint k).add (integrable_const _)]
  calc (a : ℝ) * ∑ k ∈ range a, ∫ ω, (8 * C ^ 2 *
          (∑ i ∈ range b, increment κ g (b * k + i) ω) ^ 2 + 2 * C ^ 4) ∂markovChainLaw ν κ
      ≤ a * ∑ k ∈ range a, (8 * C ^ 2 * (b * C ^ 2) + 2 * C ^ 4) := by
        gcongr with k _
        rw [integral_add (hint k) (integrable_const _), integral_const_mul, integral_const,
          probReal_univ, one_smul]
        gcongr
        exact integral_sq_sum_increment_le hD _ _
    _ = 8 * a ^ 2 * b * C ^ 4 + 2 * a ^ 2 * 1 * C ^ 4 := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ 8 * a ^ 2 * b * C ^ 4 + 2 * a ^ 2 * b * C ^ 4 := by
        gcongr; exact_mod_cast hb
    _ = _ := by ring

/-- The sum of the squares of `n` martingale differences differs from the sum of their conditional
means by a random variable of second moment at most `n K²`. -/
private theorem integral_sq_sum_sq_increment_sub_le
    (hK : ∀ x y, |(g y - (κ.transitionMatrix *ᵥ g) x) ^ 2 - Var[g; κ x]| ≤ K) (n : ℕ) :
    ∫ ω, (∑ j ∈ range n, increment κ g j ω ^ 2 - ∑ j ∈ range n, Var[g; κ (ω j)]) ^ 2
      ∂markovChainLaw ν κ ≤ n * K ^ 2 := by
  simp only [← sum_sub_distrib]
  have hV (j : ℕ) : MemLp (fun ω : ℕ → S ↦ Var[g; κ (ω j)]) ⊤ (markovChainLaw ν κ) :=
    memLp_top_comp_eval_eval (fun x _ ↦ Var[g; κ x]) j j _
  have hL (j : ℕ) := (memLp_top_sq (memLp_top_increment (κ := κ) g j _)).sub (hV j)
  have hHm (j : ℕ) : StronglyMeasurable[Filtration.piLE j] fun ω : ℕ → S ↦ Var[g; κ (ω j)] :=
    ((measurable_of_finite fun x ↦ Var[g; κ x]).comp (Filtration.adapted_piLE j)).stronglyMeasurable
  rw [TauCeti.MeasureTheory.integral_sq_sum_range_of_condExp_eq_zero (ℱ := Filtration.piLE)
    (Y := fun j ω ↦ increment κ g j ω ^ 2 - Var[g; κ (ω j)])
    (fun j ↦ stronglyMeasurable_piLE_succ
      (fun x y ↦ (g y - (κ.transitionMatrix *ᵥ g) x) ^ 2 - Var[g; κ x]) j)
    (fun j ↦ (hL j).mono_exponent le_top) (fun j ↦ ?_)]
  · refine (sum_le_sum fun j _ ↦ integral_mono (g := fun _ ↦ K ^ 2)
      ((hL j).mono_exponent le_top).integrable_sq (integrable_const _) fun ω ↦ ?_).trans_eq
        (by simp)
    have h := abs_le.1 (hK (ω j) (ω (j + 1)))
    exact sq_le_sq' h.1 h.2
  · have hi := (hV j).integrable le_top
    have h2 : (markovChainLaw ν κ)[fun ω ↦ increment κ g j ω ^ 2 | Filtration.piLE j] =ᵐ[_] _ :=
      Measure.condExp_sub_transitionMatrix_mulVec_sq_markovChainLaw κ ν g j
    filter_upwards [condExp_sub ((memLp_top_sq (memLp_top_increment g j _)).integrable le_top) hi
      (Filtration.piLE j), h2] with ω h1 h2
    refine h1.trans ?_
    rw [Pi.sub_apply, h2, condExp_of_stronglyMeasurable (Filtration.piLE.le j) (hHm j) hi]
    exact sub_self _

/-- The second moment of the centred sum of `f` over the first `n` states is at most
`2 n C² + 2 C²`. -/
private theorem integral_sq_sum_sub_le (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m)
    (hD : ∀ x y, |g y - (κ.transitionMatrix *ᵥ g) x| ≤ C) (hgC : ∀ x y, |g x - g y| ≤ C) (n : ℕ) :
    ∫ ω, (∑ j ∈ range n, (f (ω j) - m)) ^ 2 ∂markovChainLaw ν κ ≤
      2 * (n * C ^ 2) + 2 * C ^ 2 := by
  have hpt (ω : ℕ → S) : (∑ j ∈ range n, (f (ω j) - m)) ^ 2 ≤
      2 * (∑ i ∈ range n, increment κ g (0 + i) ω) ^ 2 + 2 * C ^ 2 := by
    have h := κ.sum_range_sub_eq_of_poisson hg ω n
    simp only [h, zero_add]
    change (∑ i ∈ range n, increment κ g i ω + (g (ω 0) - g (ω n))) ^ 2 ≤ _
    have hr := sq_le_sq' (abs_le.1 (hgC (ω 0) (ω n))).1 (abs_le.1 (hgC (ω 0) (ω n))).2
    nlinarith [sq_nonneg (∑ i ∈ range n, increment κ g i ω - (g (ω 0) - g (ω n)))]
  have hi := ((memLp_top_sum_increment (κ := κ) g 0 n (markovChainLaw ν κ)).mono_exponent
    (p := 2) le_top).integrable_sq.const_mul 2
  have hf : MemLp (fun ω : ℕ → S ↦ ∑ j ∈ range n, (f (ω j) - m)) ⊤ (markovChainLaw ν κ) :=
    memLp_finsetSum _ fun j _ ↦ memLp_top_comp_eval_eval (fun x _ ↦ f x - m) j j _
  refine (integral_mono (hf.mono_exponent le_top).integrable_sq (hi.add (integrable_const _))
    hpt).trans ((integral_add hi (integrable_const _)).trans_le ?_)
  rw [integral_const_mul, integral_const, probReal_univ, one_smul]
  gcongr
  exact integral_sq_sum_increment_le hD 0 n

variable [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
  {a b : ℕ → ℕ}

/-- The mean of the squared centred batch sums per step converges in probability to the stationary
mean of the row variances of a solution of the Poisson equation. -/
private theorem tendstoInMeasure_sumSqBatch_div (hπ : κ.Invariant π)
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m)
    (hD : ∀ x y, |g y - (κ.transitionMatrix *ᵥ g) x| ≤ C) (hgC : ∀ x y, |g x - g y| ≤ C)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    TendstoInMeasure (markovChainLaw ν κ)
      (fun i ω ↦ sumSqBatch f m (a i) (b i) ω / (b i * a i)) atTop
      fun _ ↦ ∫ x, Var[g; κ x] ∂π := by
  obtain ⟨K, hK⟩ := Finite.exists_le fun p : S × S ↦
    |(g p.2 - (κ.transitionMatrix *ᵥ g) p.1) ^ 2 - Var[g; κ p.1]|
  have ha' : Tendsto (fun i ↦ (a i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hb' : Tendsto (fun i ↦ (b i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hb
  have hpos : ∀ᶠ i in atTop, (0 : ℝ) < a i ∧ (0 : ℝ) < b i :=
    (ha'.eventually_gt_atTop 0).and (hb'.eventually_gt_atTop 0)
  have hR (n : ℕ) : MemLp (fun ω ↦ ∑ j ∈ range n, increment κ g j ω ^ 2) ⊤ (markovChainLaw ν κ) :=
    memLp_finsetSum _ fun j _ ↦ memLp_top_sq (memLp_top_increment g j _)
  have hV (n : ℕ) : MemLp (fun ω : ℕ → S ↦ ∑ j ∈ range n, Var[g; κ (ω j)]) ⊤
      (markovChainLaw ν κ) :=
    memLp_finsetSum _ fun j _ ↦ memLp_top_comp_eval_eval (fun x _ ↦ Var[g; κ x]) j j _
  -- The boundary terms of the batches: this needs `b → ∞`.
  have h1 := tendstoInMeasure_div_of_integral_sq_le (c := fun i ↦ (b i : ℝ) * a i)
    (fun i ↦ (memLp_top_sumSqBatch f m (a i) (b i) (markovChainLaw ν κ)).sub
      (memLp_top_sumSqBatchIncrement (κ := κ) g (a i) (b i) _))
    ((hb.eventually_ge_atTop 1).mono fun i hi ↦
      integral_sq_sumSqBatch_sub_le hg hD hgC (a i) hi)
    ((hb'.const_div_atTop (10 * C ^ 4)).congr' (hpos.mono fun i ⟨_, _⟩ ↦ by field_simp))
  -- The products of different differences of one batch: this needs `a → ∞`.
  have h2 := tendstoInMeasure_div_of_integral_sq_le (c := fun i ↦ (b i : ℝ) * a i)
    (fun i ↦ (memLp_top_sumSqBatchIncrement (κ := κ) g (a i) (b i) (markovChainLaw ν κ)).sub
      (hR (b i * a i)))
    (.of_forall fun i ↦ TauCeti.MeasureTheory.integral_sq_sum_sq_sum_sub_sum_sq_le
      (stronglyMeasurable_increment g) (fun _ _ ↦ hD _ _)
      (Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw κ ν g) (a i) (b i))
    ((ha'.const_div_atTop (4 * C ^ 4)).congr' (hpos.mono fun i ⟨_, _⟩ ↦ by field_simp))
  -- The squared differences around their conditional means.
  have h3 := tendstoInMeasure_div_of_integral_sq_le (c := fun i ↦ (b i : ℝ) * a i)
    (fun i ↦ (hR (b i * a i)).sub (hV (b i * a i)))
    (.of_forall fun i ↦ integral_sq_sum_sq_increment_sub_le (fun x y ↦ hK (x, y)) (b i * a i))
    (((hb'.atTop_mul_atTop₀ ha').const_div_atTop (K ^ 2)).congr'
      (hpos.mono fun i ⟨_, _⟩ ↦ by push_cast; field_simp))
  -- The ergodic theorem for the conditional means.
  have h4 := (tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (hV n).aestronglyMeasurable.const_smul (n : ℝ)⁻¹)
    (hπ.ae_tendsto_inv_smul_sum_range_markovChainLaw (f := fun x ↦ Var[g; κ x])
      Integrable.of_finite ν)).comp (hb.atTop_mul_atTop₀ ha)
  rw [← tendstoInProbability_iff_tendstoInMeasure] at h1 h2 h3 h4
  have h := ((h1.add h2).add h3).add h4
  rw [add_zero, add_zero, zero_add] at h
  refine (tendstoInProbability_iff_tendstoInMeasure.1 h).congr (fun i ↦ ae_of_all _ fun ω ↦ ?_) .rfl
  simp only [Pi.sub_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring

/-- **Consistency of batch means.** For a finite irreducible chain with stationary law `π`, started
from any initial probability `ν`, the batch-means estimator with `a i → ∞` batches of length
`b i → ∞` converges in probability to the asymptotic variance `σ²(f)`. Aperiodicity is not
assumed. -/
theorem tendstoInMeasure_batchMeansVariance [DecidableEq S] (hπ : κ.Invariant π) (ν : Measure S)
    [IsProbabilityMeasure ν] (f : S → ℝ) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    TendstoInMeasure (markovChainLaw ν κ) (fun i ω ↦ batchMeansVariance f (a i) (b i) ω) atTop
      fun _ ↦ κ.asymptoticVariance π f := by
  set m := ∫ y, f y ∂π
  -- A solution `g` of the Poisson equation, and a bound `C` for its increments.
  have hA := Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  have hg := Kernel.fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec hπ hA f
  set g := κ.fundamentalMatrix π *ᵥ f
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : S × S ↦
    max |g p.2 - (κ.transitionMatrix *ᵥ g) p.1| |g p.1 - g p.2|
  have hD (x y : S) : |g y - (κ.transitionMatrix *ᵥ g) x| ≤ C := (le_max_left _ _).trans (hC (x, y))
  have hgC (x y : S) : |g x - g y| ≤ C := (le_max_right _ _).trans (hC (x, y))
  have ha' : Tendsto (fun i ↦ (a i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have h1 := tendstoInMeasure_sumSqBatch_div (ν := ν) hπ (congrFun hg) hD hgC ha hb
  rw [hπ.integral_variance_eq_sum_measureReal_mul_sub_sq,
    ← Kernel.asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq hπ hA hg] at h1
  -- The centred sum of all terms.
  have h2 : TendstoInMeasure (markovChainLaw ν κ)
      (fun i ω ↦ (∑ j ∈ range (b i * a i), (f (ω j) - m)) / √(b i * a i ^ 2)) atTop fun _ ↦ 0 := by
    refine tendstoInMeasure_div_of_integral_sq_le
      (fun i ↦ memLp_finsetSum _ fun j _ ↦ memLp_top_comp_eval_eval (fun x _ ↦ f x - m) j j _)
      (u := fun i ↦ 4 * C ^ 2 * (b i * a i)) ?_ ?_
    · filter_upwards [ha.eventually_ge_atTop 1, hb.eventually_ge_atTop 1] with i hi hi'
      have hn : (1 : ℝ) ≤ b i * a i := by exact_mod_cast Nat.mul_pos hi' hi
      refine (integral_sq_sum_sub_le (congrFun hg) hD hgC _).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg C)]
    · refine (ha'.const_div_atTop (4 * C ^ 2)).congr' ?_
      filter_upwards [ha.eventually_ge_atTop 1, hb.eventually_ge_atTop 1] with i hi hi'
      have _ : (0 : ℝ) < a i := by exact_mod_cast hi
      have _ : (0 : ℝ) < b i := by exact_mod_cast hi'
      rw [Real.sq_sqrt (by positivity)]
      field_simp
  have h3 : TendstoInMeasure (markovChainLaw ν κ) (fun i (_ : ℕ → S) ↦ (a i : ℝ) / (a i + -1))
      atTop fun _ ↦ 1 :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ (tendsto_natCast_div_add_atTop (-1 : ℝ)).comp ha)
  -- The estimator is a continuous function of these three.
  rw [← tendstoInProbability_iff_tendstoInMeasure] at h1 h2 h3
  have h := (h1.prodMk (h2.prodMk h3)).continuousAt_comp
    (g := fun p : ℝ × ℝ × ℝ ↦ p.2.2 * (p.1 - p.2.1 ^ 2)) (by fun_prop)
  rw [tendstoInProbability_iff_tendstoInMeasure] at h
  refine h.congr' ?_ (.of_forall fun _ ↦ by simp)
  filter_upwards [ha.eventually_ge_atTop 1, hb.eventually_ge_atTop 1] with i hi hi'
  refine ae_of_all _ fun ω ↦ ?_
  dsimp only
  rw [batchMeansVariance_eq_mul_sub f hi hi' m, div_pow, Real.sq_sqrt (by positivity), Nat.cast_mul,
    sub_eq_add_neg (a i : ℝ)]
  rfl

end Consistency

end TauCeti.Probability
