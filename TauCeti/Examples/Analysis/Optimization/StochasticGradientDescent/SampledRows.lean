/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Analysis.Optimization.StochasticGradientDescent
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Optimization.LeastSquares
import TauCeti.Examples.Analysis.Optimization.StochasticGradientDescent.Basic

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

* **Bounded spread gives stochastic gradient descent.** If the spread is almost surely at most
  `σ ^ 2` at every iterate, sampling one row per step is stochastic gradient descent on the loss
  (`TauCeti.Examples.SampledRows.isSGD`), an instance of `TauCeti.IsSGD.of_indep_index`.
* **The spread is bounded for equal rows, not in general.** When every row `a i` is the same
  vector `v`, the spread is the constant `‖v‖ ^ 2` times the variance of the data
  (`TauCeti.Examples.SampledRows.spread_const`), so the bound along the iterates is automatic. For
  the rows `a = (1, 2)`, `b = (0, 0)` on `ℝ` the spread is `9 / 4 * y ^ 2`
  (`TauCeti.Examples.SampledRows.spread_one_two`), which is unbounded in `y`
  (`TauCeti.Examples.SampledRows.not_bddAbove_spread_one_two`): the conditional variance of the
  sampled row gradient grows quadratically with the iterate, and
  `TauCeti.Examples.SampledRows.isSGD` applies only to runs whose iterates are almost surely bounded
  by one constant.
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
  SIAM Rev. 60 (2018), 223–311, Section 4 (sampling one term of a finite sum). The variance
  assumption (4.8) there, a bound `M + M_V * ‖∇ F‖ ^ 2` along the iterates, is weaker than the
  bound of `TauCeti.IsSGD` by one constant `σ ^ 2` along the iterates, which is its case `M_V = 0`.
  The rows `a = (1, 2)`, `b = (0, 0)` always satisfy (4.8), since their loss has
  `‖∇ F y‖ ^ 2 = 25 / 4 * y ^ 2`, although no constant bounds their spread at every point `y`.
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

omit [CompleteSpace E] in
/-- The defining formula of the least-squares loss. -/
theorem loss_def (a : ι → E) (b : ι → ℝ) (y : E) :
    loss a b y = ∑ i, (Fintype.card ι : ℝ)⁻¹ * ((⟪a i, y⟫ - b i) ^ 2 / 2) :=
  (rfl)

/-- The gradient `(⟪a i, y⟫ - b i) • a i` of the loss `(⟪a i, y⟫ - b i) ^ 2 / 2` of row `i`. -/
noncomputable def rowGradient (a : ι → E) (b : ι → ℝ) (i : ι) (y : E) : E :=
  (⟪a i, y⟫ - b i) • a i

omit [Fintype ι] [CompleteSpace E] in
/-- The defining formula of the row gradient. -/
theorem rowGradient_def (a : ι → E) (b : ι → ℝ) (i : ι) (y : E) :
    rowGradient a b i y = (⟪a i, y⟫ - b i) • a i :=
  (rfl)

/-- The gradient of the least-squares loss is the average of the gradients of its rows. -/
theorem hasGradientAt_loss (a : ι → E) (b : ι → ℝ) (y : E) :
    HasGradientAt (loss a b) (∑ i, (Fintype.card ι : ℝ)⁻¹ • rowGradient a b i y) y := by
  -- Row `i` is the least-squares objective of the functional `⟪a i, ·⟫`.
  have hrow (i : ι) : HasGradientAt (fun z ↦ (⟪a i, z⟫ - b i) ^ 2 / 2) (rowGradient a b i y) y := by
    simpa [rowGradient_def, ContinuousLinearMap.adjoint_innerSL_apply] using
      (innerSL ℝ (a i)).hasGradientAt_leastSquares (b i) y
  rw [hasGradientAt_iff_hasFDerivAt]
  convert HasFDerivAt.sum (u := univ) fun i _ ↦
    (hrow i).hasFDerivAt.const_mul (Fintype.card ι : ℝ)⁻¹ using 1
  · ext z
    simp [loss_def]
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
  calc dist (rowGradient a b i y) (rowGradient a b i z)
      = |⟪a i, y - z⟫| * ‖a i‖ := by
        rw [dist_eq_norm, rowGradient_def, rowGradient_def, ← sub_smul, sub_sub_sub_cancel_right,
          ← inner_sub_right, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖a i‖ * ‖y - z‖ * ‖a i‖ := by
        gcongr
        exact abs_real_inner_le_norm _ _
    _ = ↑(‖a i‖₊ ^ 2) * dist y z := by
        rw [dist_eq_norm, NNReal.coe_pow, coe_nnNorm]
        ring

/-- The spread `(1 / m) * ∑ i, ‖rowGradient a b i y - ∇ (loss a b) y‖ ^ 2` of the row gradients
around their average: the variance of the gradient of a uniformly sampled row. -/
noncomputable def spread (a : ι → E) (b : ι → ℝ) (y : E) : ℝ :=
  ∑ i, (Fintype.card ι : ℝ)⁻¹ * ‖rowGradient a b i y - ∇ (loss a b) y‖ ^ 2

/-- The defining formula of the spread of the row gradients. -/
theorem spread_def (a : ι → E) (b : ι → ℝ) (y : E) :
    spread a b y =
      ∑ i, (Fintype.card ι : ℝ)⁻¹ * ‖rowGradient a b i y - ∇ (loss a b) y‖ ^ 2 :=
  (rfl)

/-- When every row `a i` is the same vector `v`, the gradient of the least-squares loss at `y` is
`(⟪v, y⟫ - c) • v`, with `c` the mean of the data. -/
theorem gradient_loss_const [Nonempty ι] (v : E) (b : ι → ℝ) (y : E) :
    ∇ (loss (fun _ ↦ v) b) y = (⟪v, y⟫ - finiteMean ℝ b) • v := by
  have h := finiteMean_sub_const (R := ℝ) b ⟪v, y⟫
  rw [finiteMean_eq_inv_smul_sum, smul_eq_mul] at h
  rw [gradient_loss, ← neg_sub (finiteMean ℝ b), ← h]
  simp only [rowGradient_def, ← sum_smul, smul_smul, ← mul_sum, ← mul_neg, ← sum_neg_distrib,
    neg_sub]

/-- When every row `a i` is the same vector `v`, the spread does not depend on the point: it is
`‖v‖ ^ 2` times the variance of the data, the mean of `(b i - c) ^ 2` for the mean `c` of the
data. -/
theorem spread_const (v : E) (b : ι → ℝ) (y : E) :
    spread (fun _ ↦ v) b y = ‖v‖ ^ 2 * finiteMean ℝ fun i ↦ (b i - finiteMean ℝ b) ^ 2 := by
  cases isEmpty_or_nonempty ι
  · simp [spread_def]
  simp only [spread_def, gradient_loss_const, rowGradient_def, ← sub_smul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, finiteMean_eq_inv_smul_sum (R := ℝ) fun i ↦ (b i - _) ^ 2,
    smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Two rows of different lengths.** For the rows `a = (1, 2)` and `b = (0, 0)` on `ℝ`, the
spread at `y` is `9 / 4 * y ^ 2`. -/
theorem spread_one_two (y : ℝ) : spread ![(1 : ℝ), 2] 0 y = 9 / 4 * y ^ 2 := by
  simp only [spread_def, gradient_loss, rowGradient_def, Fin.sum_univ_two, Fintype.card_fin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero, RCLike.inner_apply,
    conj_trivial, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  ring

/-- The spread of the rows `a = (1, 2)`, `b = (0, 0)` is bounded by no constant. So for these rows
the bound along the iterates that `TauCeti.Examples.SampledRows.isSGD` assumes is a condition on the
run, which no `σ` guarantees for every sequence of iterates. -/
theorem not_bddAbove_spread_one_two : ¬BddAbove (Set.range (spread ![(1 : ℝ), 2] 0)) := by
  rintro ⟨C, hC⟩
  have h := hC ⟨|C| + 1, rfl⟩
  rw [spread_one_two] at h
  nlinarith [abs_nonneg C, le_abs_self C, sq_nonneg (|C| + 1)]

/-! ### Sampling a row uniformly -/

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {m m₀ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℕ m₀} {I : ℕ → Ω → ι} {x : ℕ → Ω → E} {η : ℕ → ℝ} {σ : ℝ}

/-- **The conditional variance of a sampled row.** Let the row index `J` be uniform on the rows
and independent of the sub-σ-algebra `m`, and let `y` be a square integrable `m`-measurable point.
Given `m`, the conditional variance of the gradient of the sampled row at `y` is exactly the
spread at `y`. -/
theorem condExp_norm_rowGradient_sub_sq [IsFiniteMeasure P] {J : Ω → ι} (hm : m ≤ m₀)
    (hJ : Measurable J) (hind : Indep (MeasurableSpace.comap J inferInstance) m P)
    (hlaw : ∀ i, P.real (J ⁻¹' {i}) = (Fintype.card ι : ℝ)⁻¹) (a : ι → E) (b : ι → ℝ)
    {y : Ω → E} (hy : StronglyMeasurable[m] y) (hy₂ : MemLp y 2 P) :
    P[fun ω ↦ ‖rowGradient a b (J ω) (y ω) - ∇ (loss a b) (y ω)‖ ^ 2 | m] =ᵐ[P]
      fun ω ↦ spread a b (y ω) := by
  simpa only [spread_def] using condExp_norm_eval_index_sub_gradient_sq hm
    (fun i ↦ lipschitzWith_rowGradient a b i) hJ hind hlaw (gradient_loss a b) hy hy₂

/-- **Sampled rows give stochastic gradient descent.** Let the row index `I n` be uniform on the
rows, revealed at time `n + 1` and independent of the past `ℱ n`, and let the spread of the row
gradients be almost surely at most `σ ^ 2` at every iterate. Then the recursion
`x (n + 1) = x n - η n • rowGradient a b (I n) (x n)`, started at a square integrable point known
at time `0`, is stochastic gradient descent on the least-squares loss. -/
theorem isSGD [IsFiniteMeasure P] {a : ι → E} {b : ι → ℝ} (hx₀ : StronglyMeasurable[ℱ 0] (x 0))
    (hx : MemLp (x 0) 2 P)
    (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n • rowGradient a b (I n ω) (x n ω))
    (hI : ∀ n, Measurable[ℱ (n + 1)] (I n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (I n) inferInstance) (ℱ n) P)
    (hlaw : ∀ n i, P.real (I n ⁻¹' {i}) = (Fintype.card ι : ℝ)⁻¹)
    (hvar : ∀ n, ∀ᵐ ω ∂P, spread a b (x n ω) ≤ σ ^ 2) :
    IsSGD ℱ P (loss a b) η σ x fun n ω ↦ rowGradient a b (I n ω) (x n ω) :=
  .of_indep_index (fun i ↦ lipschitzWith_rowGradient a b i) hx₀ hx hstep hI hind hlaw
    (gradient_loss a b) fun n ↦ by simpa only [spread_def] using hvar n

/-! ### Fitting a constant: the running mean -/

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The row gradient of a constant fit is the residual: with every row `a i = 1` on `ℝ`,
`rowGradient a b i y = y - b i`. -/
theorem rowGradient_one (b : ι → ℝ) (i : ι) (y : ℝ) :
    rowGradient (fun _ ↦ (1 : ℝ)) b i y = y - b i := by
  simp [rowGradient_def, RCLike.inner_apply]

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

/-- The mean square error of the running mean, for a square integrable start known at time `0`. -/
private theorem integral_sub_mean_sq_of_memLp [IsProbabilityMeasure P] {x : ℕ → Ω → ℝ} {b : ι → ℝ}
    (hx₀ : StronglyMeasurable[ℱ 0] (x 0)) (hx : MemLp (x 0) 2 P)
    (hstep : ∀ n ω, x (n + 1) ω =
      x n ω - (n + 1 : ℝ)⁻¹ • rowGradient (fun _ ↦ (1 : ℝ)) b (I n ω) (x n ω))
    (hI : ∀ n, Measurable[ℱ (n + 1)] (I n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (I n) inferInstance) (ℱ n) P)
    (hlaw : ∀ n i, P.real (I n ⁻¹' {i}) = (Fintype.card ι : ℝ)⁻¹) (n : ℕ) :
    ∫ ω, (x (n + 1) ω - finiteMean ℝ b) ^ 2 ∂P =
      finiteMean ℝ (fun i ↦ (b i - finiteMean ℝ b) ^ 2) / (n + 1) := by
  have : Nonempty ι := P.nonempty_of_neZero.map (I 0)
  set c := finiteMean ℝ b
  set V := finiteMean ℝ fun i ↦ (b i - c) ^ 2 with hVdef
  have hV : 0 ≤ V := by
    rw [hVdef, finiteMean_eq_inv_smul_sum]
    exact smul_nonneg (by positivity) (sum_nonneg fun i _ ↦ sq_nonneg _)
  have hspread (y : ℝ) : spread (fun _ ↦ (1 : ℝ)) b y = V := by
    rw [spread_const, norm_one, one_pow, one_mul]
  have hgrad (y : ℝ) : ∇ (loss (fun _ ↦ (1 : ℝ)) b) y = y - c := by
    simp [gradient_loss_const, c]
  have h : IsSGD ℱ P (loss (fun _ ↦ (1 : ℝ)) b) (fun n ↦ (n + 1 : ℝ)⁻¹) √V x
      fun n ω ↦ rowGradient (fun _ ↦ (1 : ℝ)) b (I n ω) (x n ω) :=
    isSGD hx₀ hx hstep hI hind hlaw fun k ↦ .of_forall fun ω ↦ by rw [hspread, Real.sq_sqrt hV]
  have hvar (k : ℕ) : P[fun ω ↦ ‖rowGradient (fun _ ↦ (1 : ℝ)) b (I k ω) (x k ω) -
      ∇ (loss (fun _ ↦ (1 : ℝ)) b) (x k ω)‖ ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ √V ^ 2 := by
    simpa only [hspread, Real.sq_sqrt hV] using
      condExp_norm_rowGradient_sub_sq (ℱ.le k) ((hI k).mono (ℱ.le _) le_rfl) (hind k) (hlaw k)
        (fun _ ↦ (1 : ℝ)) b (h.adapted k) (h.memLp_iterate hx k)
  -- One step on the quadratic of centre `c`:
  -- `E[(x (k + 1) - c) ^ 2] = (1 - η k) ^ 2 * E[(x k - c) ^ 2] + η k ^ 2 * V`.
  have hrec (k : ℕ) : ∫ ω, (x (k + 1) ω - c) ^ 2 ∂P =
      (1 - (k + 1 : ℝ)⁻¹) ^ 2 * (∫ ω, (x k ω - c) ^ 2 ∂P) + (k + 1 : ℝ)⁻¹ ^ 2 * V := by
    simpa only [Real.norm_eq_abs, sq_abs, mul_one, Real.sq_sqrt hV] using
      StochasticGradientDescent.integral_norm_succ_sub_sq (μ := 1) h (by simpa using hgrad)
        (hvar k) hx
  induction n with
  | zero =>
    rw [hrec]
    simp
  | succ n ih =>
    rw [hrec, ih]
    push_cast
    field_simp
    ring

/-- **The mean square error of the running mean.** Let the row index `I n` be uniform on the data
`b`, revealed at time `n + 1` and independent of the past `ℱ n`. Stochastic gradient descent with
steps `1 / (n + 1)` for fitting a constant to `b` is after `n + 1` steps at mean square distance
`V / (n + 1)` from the mean `c` of the data, the minimizer of the loss, where the mean `V` of
`(b i - c) ^ 2` is the variance of the data. Nothing is assumed of the start, which the first step,
of length `1`, forgets. -/
theorem integral_sub_mean_sq [IsProbabilityMeasure P] {x : ℕ → Ω → ℝ} {b : ι → ℝ}
    (hstep : ∀ n ω, x (n + 1) ω =
      x n ω - (n + 1 : ℝ)⁻¹ • rowGradient (fun _ ↦ (1 : ℝ)) b (I n ω) (x n ω))
    (hI : ∀ n, Measurable[ℱ (n + 1)] (I n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (I n) inferInstance) (ℱ n) P)
    (hlaw : ∀ n i, P.real (I n ⁻¹' {i}) = (Fintype.card ι : ℝ)⁻¹) (n : ℕ) :
    ∫ ω, (x (n + 1) ω - finiteMean ℝ b) ^ 2 ∂P =
      finiteMean ℝ (fun i ↦ (b i - finiteMean ℝ b) ^ 2) / (n + 1) := by
  -- Restart from `0`: the iterates after the first step do not change.
  refine integral_sub_mean_sq_of_memLp (x := fun k ↦ if k = 0 then 0 else x k)
    (by simpa using stronglyMeasurable_zero) (by simp) ?_ hI hind hlaw n
  rintro (_ | k) ω
  · simpa [rowGradient_one] using hstep 0 ω
  · simpa using hstep (k + 1) ω

end TauCeti.Examples.SampledRows
