/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.StochasticGradientDescent
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Independence.CondExp

/-!
# Stochastic gradient descent on least squares with sampled rows

Let `(a i, b i)`, for `i` in a finite type with `m` elements, be the rows of a least-squares
problem on a real Hilbert space, with loss `(1 / m) * ∑ i, (⟪a i, y⟫ - b i) ^ 2 / 2`
(`TauCeti.Examples.SampledRows.loss`). Its gradient is the average of the row gradients
`(⟪a i, y⟫ - b i) • a i` (`TauCeti.Examples.SampledRows.rowGradient`), so the gradient of a
uniformly sampled row is an unbiased gradient oracle. Given the past, its conditional variance is
exactly the spread `(1 / m) * ∑ i, ‖rowGradient a b i y - ∇ (loss a b) y‖ ^ 2` of the row
gradients at the current iterate `y` (`TauCeti.Examples.SampledRows.spread`,
`TauCeti.Examples.SampledRows.condExp_norm_rowGradient_sub_sq`). This file checks what the
general theory of stochastic gradient descent says about it.

* **Bounded spread gives stochastic gradient descent.** If the spread is at most `σ ^ 2`
  everywhere, sampling one row per step is stochastic gradient descent on the loss
  (`TauCeti.Examples.SampledRows.isSGD`), an instance of `TauCeti.IsSGD.of_indep_index`.
* **The spread is bounded for rows of one direction, not in general.** When every row has the
  same direction `v`, the spread is the constant `‖v‖ ^ 2` times the variance of the data
  (`TauCeti.Examples.SampledRows.spread_const`). For the rows `a = (1, 2)`, `b = (0, 0)` on `ℝ` it
  is `9 / 4 * y ^ 2` (`TauCeti.Examples.SampledRows.spread_one_two`), which is unbounded
  (`TauCeti.Examples.SampledRows.not_bddAbove_spread_one_two`), so the bounded-variance hypothesis
  of the general theory fails there: the conditional variance of the sampled row gradient grows
  quadratically with the iterate.
* **Fitting a constant is the running mean.** With every row `a i = 1` on `ℝ` the loss fits a
  constant to the data `b`, its minimizer is the mean `c = (1 / m) * ∑ i, b i` of the data, and
  with the steps `1 / (n + 1)` stochastic gradient descent is the running mean of the sampled data
  (`TauCeti.Examples.SampledRows.natCast_mul_eq_sum`). Its mean square distance to `c` after
  `n + 1` steps is exactly `V / (n + 1)`, with `V` the variance of the data, whatever the start
  (`TauCeti.Examples.SampledRows.integral_sub_mean_sq`). This is the classical error `V / n` of
  the sample mean, of the order `1 / n` of the rate `TauCeti.sgd_strongConvex_rate` of stochastic
  gradient descent with decreasing steps on a strongly convex function.

All declarations are in the namespace `TauCeti.Examples.SampledRows`.

## References

* L. Bottou, F. E. Curtis and J. Nocedal, *Optimization methods for large-scale machine learning*,
  SIAM Rev. 60 (2018), 223–311, Section 4 (sampling one term of a finite sum, and the bounded
  variance assumption (4.8)).
-/

public section

open Finset MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Gradient NNReal RealInnerProductSpace

namespace TauCeti.Examples.SampledRows

variable {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- The least-squares loss `y ↦ (1 / m) * ∑ i, (⟪a i, y⟫ - b i) ^ 2 / 2` of the `m` rows
`(a i, b i)`. -/
noncomputable def loss (a : ι → E) (b : ι → ℝ) (y : E) : ℝ :=
  ∑ i, (Fintype.card ι : ℝ)⁻¹ * ((⟪a i, y⟫ - b i) ^ 2 / 2)

/-- The gradient `(⟪a i, y⟫ - b i) • a i` of the loss `(⟪a i, y⟫ - b i) ^ 2 / 2` of row `i`. -/
noncomputable def rowGradient (a : ι → E) (b : ι → ℝ) (i : ι) (y : E) : E :=
  (⟪a i, y⟫ - b i) • a i

/-- The gradient of the least-squares loss is the average of the gradients of its rows. -/
theorem hasGradientAt_loss (a : ι → E) (b : ι → ℝ) (y : E) :
    HasGradientAt (loss a b) (∑ i, (Fintype.card ι : ℝ)⁻¹ • rowGradient a b i y) y := by
  set c : ℝ := (Fintype.card ι : ℝ)⁻¹
  have hrow (i : ι) : HasFDerivAt (fun z ↦ c * ((⟪a i, z⟫ - b i) ^ 2 / 2))
      (toDual ℝ E (c • rowGradient a b i y)) y := by
    have hφ : HasDerivAt (fun r : ℝ ↦ c * ((r - b i) ^ 2 / 2)) (c * (⟪a i, y⟫ - b i))
        ⟪a i, y⟫ :=
      have h₁ : HasDerivAt (fun r : ℝ ↦ r - b i) 1 ⟪a i, y⟫ := (hasDerivAt_id _).sub_const _
      ((h₁.pow 2).div_const 2 |>.const_mul c).congr_deriv (by simp)
    have h := hφ.comp_hasGradientAt (hasGradientAt_inner_const_left (𝕜 := ℝ) (a i) y)
    rw [hasGradientAt_iff_hasFDerivAt] at h
    rw [rowGradient, smul_smul]
    exact h
  rw [hasGradientAt_iff_hasFDerivAt]
  convert HasFDerivAt.sum (u := univ) fun i _ ↦ hrow i using 1
  · ext z
    simp [loss, c]
  · simp

/-- The gradient of the least-squares loss is the average of the gradients of its rows. -/
theorem gradient_loss (a : ι → E) (b : ι → ℝ) (y : E) :
    ∇ (loss a b) y = ∑ i, (Fintype.card ι : ℝ)⁻¹ • rowGradient a b i y :=
  (hasGradientAt_loss a b y).gradient

omit [Fintype ι] [CompleteSpace E] in
/-- The row gradient `y ↦ (⟪a i, y⟫ - b i) • a i` is `‖a i‖ ^ 2`-Lipschitz. -/
theorem lipschitzWith_rowGradient (a : ι → E) (b : ι → ℝ) (i : ι) :
    LipschitzWith (‖a i‖₊ ^ 2) (rowGradient a b i) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, rowGradient, rowGradient, ← sub_smul, norm_smul,
    sub_sub_sub_cancel_right, ← inner_sub_right, NNReal.coe_pow, coe_nnNorm, sq, mul_assoc,
    mul_comm]
  gcongr
  exact (Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm _ _)

/-- The spread `(1 / m) * ∑ i, ‖rowGradient a b i y - ∇ (loss a b) y‖ ^ 2` of the row gradients
around their average: the variance of the gradient of a uniformly sampled row. -/
noncomputable def spread (a : ι → E) (b : ι → ℝ) (y : E) : ℝ :=
  ∑ i, (Fintype.card ι : ℝ)⁻¹ * ‖rowGradient a b i y - ∇ (loss a b) y‖ ^ 2

/-- When every row has the same direction `v`, the spread does not depend on the point: it is
`‖v‖ ^ 2` times the variance `(1 / m) * ∑ i, (b i - c) ^ 2` of the data around their mean
`c = (1 / m) * ∑ i, b i`. -/
theorem spread_const [Nonempty ι] (v : E) (b : ι → ℝ) (y : E) :
    spread (fun _ ↦ v) b y = ‖v‖ ^ 2 *
      ∑ i, (Fintype.card ι : ℝ)⁻¹ * (b i - ∑ j, (Fintype.card ι : ℝ)⁻¹ * b j) ^ 2 := by
  have hm : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hgrad : ∇ (loss (fun _ ↦ v) b) y =
      (⟪v, y⟫ - ∑ j, (Fintype.card ι : ℝ)⁻¹ * b j) • v := by
    rw [gradient_loss]
    simp only [rowGradient, smul_smul, ← sum_smul, mul_sub, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  simp only [spread, hgrad, rowGradient, ← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Two rows of different lengths.** For the rows `a = (1, 2)` and `b = (0, 0)` on `ℝ`, the
spread at `y` is `9 / 4 * y ^ 2`. -/
theorem spread_one_two (y : ℝ) : spread ![(1 : ℝ), 2] 0 y = 9 / 4 * y ^ 2 := by
  simp only [spread, gradient_loss, rowGradient, Fin.sum_univ_two, Fintype.card_fin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero, RCLike.inner_apply,
    conj_trivial, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  ring

/-- The spread of the rows `a = (1, 2)`, `b = (0, 0)` is bounded by no constant, so for these
rows the variance hypothesis of `TauCeti.Examples.SampledRows.isSGD` holds for no `σ`. -/
theorem not_bddAbove_spread_one_two : ¬BddAbove (Set.range (spread ![(1 : ℝ), 2] 0)) := by
  rintro ⟨C, hC⟩
  have h := hC ⟨|C| + 1, rfl⟩
  rw [spread_one_two] at h
  nlinarith [abs_nonneg C, le_abs_self C, sq_nonneg (|C| + 1)]

/-! ### Sampling a row uniformly -/

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {m₀ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℕ m₀} {I : ℕ → Ω → ι} {x : ℕ → Ω → E} {η : ℕ → ℝ} {σ : ℝ}

/-- **The conditional variance of a sampled row.** Let the row index `I n` be uniform on the rows
and independent of the past `ℱ n`, and let `y` be a square integrable point known at time `n`.
Given the past, the conditional variance of the gradient of the sampled row at `y` is exactly the
spread at `y`. -/
theorem condExp_norm_rowGradient_sub_sq [IsFiniteMeasure P] {n : ℕ} (hI : Measurable (I n))
    (hind : Indep (MeasurableSpace.comap (I n) inferInstance) (ℱ n) P)
    (hlaw : ∀ i, P.real (I n ⁻¹' {i}) = (Fintype.card ι : ℝ)⁻¹) (a : ι → E) (b : ι → ℝ)
    {y : Ω → E} (hy : StronglyMeasurable[ℱ n] y) (hy₂ : MemLp y 2 P) :
    P[fun ω ↦ ‖rowGradient a b (I n ω) (y ω) - ∇ (loss a b) (y ω)‖ ^ 2 | ℱ n] =ᵐ[P]
      fun ω ↦ spread a b (y ω) := by
  have hG (i : ι) : MemLp (fun ω ↦ rowGradient a b i (y ω)) 2 P :=
    (lipschitzWith_rowGradient a b i).comp_memLp_of_isFiniteMeasure hy₂
  have hcont : Continuous (∇ (loss a b)) := by
    simp_rw [funext (gradient_loss a b)]
    exact continuous_finsetSum _ fun i _ ↦
      (lipschitzWith_rowGradient a b i).continuous.const_smul _
  have hgrad : MemLp (fun ω ↦ ∇ (loss a b) (y ω)) 2 P := by
    simp_rw [gradient_loss]
    exact memLp_finsetSum _ fun i _ ↦ (hG i).const_smul _
  filter_upwards [Probability.condExp_eval_ae_eq_sum_of_indep (ℱ.le n) hI hind
    (h := fun i ω ↦ ‖rowGradient a b i (y ω) - ∇ (loss a b) (y ω)‖ ^ 2)
    (fun i ↦ ((((lipschitzWith_rowGradient a b i).continuous.sub hcont).norm.pow 2
      ).comp_stronglyMeasurable hy))
    fun i ↦ ((hG i).sub hgrad).integrable_norm_pow two_ne_zero] with ω hω
  simp only [hω, hlaw, smul_eq_mul, spread]

/-- **Sampled rows give stochastic gradient descent.** Let the row index `I n` be uniform on the
rows, revealed at time `n + 1` and independent of the past `ℱ n`, and let the spread of the row
gradients be at most `σ ^ 2` everywhere. Then the recursion
`x (n + 1) = x n - η n • rowGradient a b (I n) (x n)`, started at a square integrable point known
at time `0`, is stochastic gradient descent on the least-squares loss. -/
theorem isSGD [IsFiniteMeasure P] {a : ι → E} {b : ι → ℝ} (hx₀ : StronglyMeasurable[ℱ 0] (x 0))
    (hx : MemLp (x 0) 2 P)
    (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n • rowGradient a b (I n ω) (x n ω))
    (hI : ∀ n, Measurable[ℱ (n + 1)] (I n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (I n) inferInstance) (ℱ n) P)
    (hlaw : ∀ n i, P.real (I n ⁻¹' {i}) = (Fintype.card ι : ℝ)⁻¹)
    (hvar : ∀ y, spread a b y ≤ σ ^ 2) :
    IsSGD ℱ P (loss a b) η σ x fun n ω ↦ rowGradient a b (I n ω) (x n ω) :=
  .of_indep_index (fun i ↦ lipschitzWith_rowGradient a b i) hx₀ hx hstep hI hind hlaw
    (gradient_loss a b) hvar


/-! ### Fitting a constant: the running mean -/

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The row gradient of a constant fit is the residual: with every row `a i = 1` on `ℝ`,
`rowGradient a b i y = y - b i`. -/
theorem rowGradient_one (b : ι → ℝ) (i : ι) (y : ℝ) :
    rowGradient (fun _ ↦ (1 : ℝ)) b i y = y - b i := by
  simp [rowGradient, RCLike.inner_apply]

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- **Stochastic gradient descent computes the running mean.** Fitting a constant to the data `b`
is least squares with every row `a i = 1` on `ℝ`. With the steps `1 / (n + 1)`, stochastic
gradient descent along the sampled rows `J 0, J 1, …` is the running mean of the sampled data,
whatever the start: `n * x n = ∑ k < n, b (J k)`. -/
theorem natCast_mul_eq_sum {x : ℕ → ℝ} {J : ℕ → ι} (b : ι → ℝ)
    (hstep : ∀ n, x (n + 1) = x n - (n + 1 : ℝ)⁻¹ • rowGradient (fun _ ↦ (1 : ℝ)) b (J n) (x n))
    (n : ℕ) : n * x n = ∑ k ∈ range n, b (J k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hstep, rowGradient_one, sum_range_succ, ← ih, smul_eq_mul, Nat.cast_succ]
    field_simp
    ring

/-- **The mean square error of the running mean.** Let the row index `I n` be uniform on the data
`b`, revealed at time `n + 1` and independent of the past `ℱ n`. Stochastic gradient descent with
steps `1 / (n + 1)` for fitting a constant to `b`, started at a square integrable point known at
time `0`, is after `n + 1` steps at mean square distance `V / (n + 1)` from the mean
`c = (1 / m) * ∑ i, b i` of the data, the minimizer of the loss, where
`V = (1 / m) * ∑ i, (b i - c) ^ 2` is the variance of the data. The start is forgotten after the
first step, of length `1`. -/
theorem integral_sub_mean_sq [IsProbabilityMeasure P] [Nonempty ι] {x : ℕ → Ω → ℝ} {b : ι → ℝ}
    (hx₀ : StronglyMeasurable[ℱ 0] (x 0)) (hx : MemLp (x 0) 2 P)
    (hstep : ∀ n ω, x (n + 1) ω =
      x n ω - (n + 1 : ℝ)⁻¹ • rowGradient (fun _ ↦ (1 : ℝ)) b (I n ω) (x n ω))
    (hI : ∀ n, Measurable[ℱ (n + 1)] (I n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (I n) inferInstance) (ℱ n) P)
    (hlaw : ∀ n i, P.real (I n ⁻¹' {i}) = (Fintype.card ι : ℝ)⁻¹) (n : ℕ) :
    ∫ ω, (x (n + 1) ω - ∑ i, (Fintype.card ι : ℝ)⁻¹ * b i) ^ 2 ∂P =
      (∑ i, (Fintype.card ι : ℝ)⁻¹ * (b i - ∑ j, (Fintype.card ι : ℝ)⁻¹ * b j) ^ 2) /
        (n + 1) := by
  set c := ∑ i, (Fintype.card ι : ℝ)⁻¹ * b i
  set V := ∑ i, (Fintype.card ι : ℝ)⁻¹ * (b i - c) ^ 2
  have hm : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hV : 0 ≤ V := sum_nonneg fun i _ ↦ by positivity
  have hspread (y : ℝ) : spread (fun _ ↦ (1 : ℝ)) b y = V := by
    rw [spread_const, norm_one, one_pow, one_mul]
  have hgrad (y : ℝ) : ∇ (loss (fun _ ↦ (1 : ℝ)) b) y = y - c := by
    simp only [gradient_loss, rowGradient_one, smul_eq_mul, mul_sub, sum_sub_distrib, c,
      ← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm, one_mul]
  have h : IsSGD ℱ P (loss (fun _ ↦ (1 : ℝ)) b) (fun n ↦ (n + 1 : ℝ)⁻¹) √V x
      fun n ω ↦ rowGradient (fun _ ↦ (1 : ℝ)) b (I n ω) (x n ω) :=
    isSGD hx₀ hx hstep hI hind hlaw fun y ↦ by rw [hspread, Real.sq_sqrt hV]
  -- One step: `E[(x (k + 1) - c) ^ 2] = (1 - η k) ^ 2 * E[(x k - c) ^ 2] + η k ^ 2 * V`.
  have hrec (k : ℕ) : ∫ ω, (x (k + 1) ω - c) ^ 2 ∂P =
      (1 - (k + 1 : ℝ)⁻¹) ^ 2 * (∫ ω, (x k ω - c) ^ 2 ∂P) + (k + 1 : ℝ)⁻¹ ^ 2 * V := by
    have hsplit := h.condExp_norm_sub_smul_oracle_sq k (y := fun ω ↦ x k ω - c)
      ((h.adapted k).sub stronglyMeasurable_const).aestronglyMeasurable
      ((h.memLp_iterate hx k).sub (memLp_const c)) (k + 1 : ℝ)⁻¹
    have hnoise := condExp_norm_rowGradient_sub_sq ((hI k).mono (ℱ.le _) le_rfl) (hind k)
      (hlaw k) (fun _ ↦ (1 : ℝ)) b (h.adapted k) (h.memLp_iterate hx k)
    have hae : P[fun ω ↦ ‖(x k ω - c) - (k + 1 : ℝ)⁻¹ •
        rowGradient (fun _ ↦ (1 : ℝ)) b (I k ω) (x k ω)‖ ^ 2 | ℱ k] =ᵐ[P]
        fun ω ↦ (1 - (k + 1 : ℝ)⁻¹) ^ 2 * (x k ω - c) ^ 2 + (k + 1 : ℝ)⁻¹ ^ 2 * V := by
      filter_upwards [hsplit, hnoise] with ω h₁ h₂
      rw [h₁, h₂, hspread, hgrad, Real.norm_eq_abs, sq_abs, smul_eq_mul]
      ring
    have hfun : (fun ω ↦ (x (k + 1) ω - c) ^ 2) = fun ω ↦ ‖(x k ω - c) - (k + 1 : ℝ)⁻¹ •
        rowGradient (fun _ ↦ (1 : ℝ)) b (I k ω) (x k ω)‖ ^ 2 := by
      funext ω
      rw [hstep, Real.norm_eq_abs, sq_abs]
      ring
    have hint : Integrable (fun ω ↦ (x k ω - c) ^ 2) P :=
      ((h.memLp_iterate hx k).sub (memLp_const c)).integrable_sq
    rw [hfun, ← integral_condExp (ℱ.le k), integral_congr_ae hae,
      integral_add (hint.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  induction n with
  | zero =>
    rw [hrec]
    simp
  | succ n ih =>
    rw [hrec, ih]
    push_cast
    field_simp
    ring

end TauCeti.Examples.SampledRows
