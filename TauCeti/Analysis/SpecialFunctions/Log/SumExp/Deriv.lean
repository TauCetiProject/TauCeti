/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Derivatives of log-sum-exp

For a finite index type `ι` and a real `β`, the function `f(x) = log ∑ᵢ exp (β xᵢ)` on
`EuclideanSpace ℝ ι` is smooth. With the weights `pᵢ(x) = exp (β xᵢ) / ∑ₖ exp (β xₖ)`, its
derivative is `v ↦ β ∑ᵢ pᵢ vᵢ` and its second derivative is
`(v, w) ↦ β² (∑ᵢ pᵢ vᵢ wᵢ - (∑ᵢ pᵢ vᵢ) (∑ᵢ pᵢ wᵢ))`, `β²` times the covariance of `v` and `w`
under the probability weights `p`. In particular the second derivative has norm at most `2 β²`
everywhere.

For `β > 0`, `β⁻¹ f` is a smooth approximation of the maximum `maxᵢ xᵢ`, within `β⁻¹ log (card ι)`
(`Finset.sup'_le_log_sum_exp`, `Finset.log_sum_exp_le_sup'_add_log_card`); its bounded second
derivative is what makes it usable as a test function in Gaussian comparison inequalities.

## Main results

* `TauCeti.contDiff_log_sum_exp_mul`: `f` is smooth.
* `TauCeti.hasFDerivAt_log_sum_exp_mul`: the derivative of `f`.
* `TauCeti.iteratedFDeriv_two_log_sum_exp_mul_apply`: the second derivative of `f`, and
  `TauCeti.iteratedFDeriv_two_log_sum_exp_mul_single` its second partial derivatives.
* `TauCeti.norm_iteratedFDeriv_two_log_sum_exp_mul_le`: `‖D²f(x)‖ ≤ 2 β²`.
-/

public section

open Real

namespace TauCeti

variable {ι : Type*} [Fintype ι]

private lemma sum_exp_mul_pos [Nonempty ι] (β : ℝ) (x : EuclideanSpace ℝ ι) :
    0 < ∑ i, exp (β * x i) :=
  Finset.sum_pos (fun _ _ ↦ exp_pos _) Finset.univ_nonempty

/-- Log-sum-exp `x ↦ log ∑ᵢ exp (β xᵢ)` is smooth. -/
theorem contDiff_log_sum_exp_mul (β : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ ι ↦ log (∑ i, exp (β * x i))) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using contDiff_const (c := (0 : ℝ))
  refine ContDiff.log ?_ fun x ↦ (sum_exp_mul_pos β x).ne'
  exact ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i).contDiff.const_smul β).exp

private lemma hasFDerivAt_sum_exp_mul (β : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i, exp (β * y i))
      (∑ i, (β * exp (β * x i)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i) x := by
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have h := (((EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i).hasFDerivAt (x := x)).const_mul β).exp
  exact h.congr_fderiv (by rw [smul_smul, mul_comm]; rfl)

/-- The derivative of log-sum-exp `f(x) = log ∑ᵢ exp (β xᵢ)` at `x` is
`v ↦ β ∑ᵢ exp (β xᵢ) vᵢ / ∑ᵢ exp (β xᵢ)`. -/
theorem hasFDerivAt_log_sum_exp_mul (β : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ log (∑ i, exp (β * y i)))
      ((∑ i, exp (β * x i))⁻¹ •
        ∑ i, (β * exp (β * x i)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i) x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using hasFDerivAt_const (0 : ℝ) x
  exact (hasFDerivAt_sum_exp_mul β x).log (sum_exp_mul_pos β x).ne'

/-- The second derivative of log-sum-exp `f(x) = log ∑ᵢ exp (β xᵢ)`: with
`Z = ∑ᵢ exp (β xᵢ)`, `D²f(x)(v, w) = β² (∑ᵢ exp (β xᵢ) vᵢ wᵢ / Z -
(∑ᵢ exp (β xᵢ) vᵢ) (∑ᵢ exp (β xᵢ) wᵢ) / Z²)`. -/
theorem iteratedFDeriv_two_log_sum_exp_mul_apply (β : ℝ) (x : EuclideanSpace ℝ ι)
    (m : Fin 2 → EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ log (∑ i, exp (β * y i))) x m =
      β ^ 2 * ((∑ i, exp (β * x i) * (m 0 i * m 1 i)) / ∑ i, exp (β * x i) -
        (∑ i, exp (β * x i) * m 0 i) * (∑ i, exp (β * x i) * m 1 i) /
          (∑ i, exp (β * x i)) ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hd : fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ log (∑ i, exp (β * y i))) = fun y ↦
      (∑ i, exp (β * y i))⁻¹ • ∑ i, (β * exp (β * y i)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i :=
    funext fun y ↦ (hasFDerivAt_log_sum_exp_mul β y).fderiv
  -- Differentiate `y ↦ Z(y)⁻¹ • ∑ᵢ β exp (β yᵢ) • projᵢ` by the product rule.
  have hinv := (hasFDerivAt_inv (𝕜 := ℝ) (sum_exp_mul_pos β x).ne').comp x
    (hasFDerivAt_sum_exp_mul β x)
  have hM : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦
      ∑ i, (β * exp (β * y i)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i)
      (∑ i, ((β * (β * exp (β * x i))) • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i)) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i).hasFDerivAt (x := x)).const_mul β
    have h' : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ β * exp (β * y i))
        ((β * (β * exp (β * x i))) • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i) x :=
      (h.exp.const_mul β).congr_fderiv (by rw [smul_smul, smul_smul]; ring_nf; rfl)
    exact h'.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i)
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦
      (∑ i, exp (β * y i))⁻¹ • ∑ i, (β * exp (β * y i)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i)
      _ x := hinv.smul hM
  rw [iteratedFDeriv_two_apply, hd, hL.fderiv]
  simp only [Function.comp_apply, Fin.isValue, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, map_sum, ContinuousLinearMap.toSpanSingleton_apply, mul_neg,
    Finset.sum_neg_distrib, neg_smul, neg_apply, Finset.mul_sum, Finset.sum_mul]
  -- Match the single sum and the double sum term by term.
  rw [mul_sub, sub_eq_add_neg]
  congr 1
  · rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.sum_div, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The second partial derivatives of log-sum-exp `f(x) = log ∑ₖ exp (β xₖ)`: with
`Z = ∑ₖ exp (β xₖ)`, `∂ᵢ∂ⱼ f(x) = β² (δᵢⱼ exp (β xᵢ) / Z - exp (β xᵢ) exp (β xⱼ) / Z²)`. -/
theorem iteratedFDeriv_two_log_sum_exp_mul_single [DecidableEq ι] (β : ℝ)
    (x : EuclideanSpace ℝ ι) (i j : ι) :
    iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ log (∑ k, exp (β * y k))) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      β ^ 2 * ((if i = j then exp (β * x i) else 0) / ∑ k, exp (β * x k) -
        exp (β * x i) * exp (β * x j) / (∑ k, exp (β * x k)) ^ 2) := by
  rw [iteratedFDeriv_two_log_sum_exp_mul_apply]
  obtain rfl | h := eq_or_ne i j
  · simp
  · simp [h, h.symm]

/-- The second derivative of log-sum-exp `x ↦ log ∑ᵢ exp (β xᵢ)` has norm at most `2 β²`. -/
theorem norm_iteratedFDeriv_two_log_sum_exp_mul_le (β : ℝ) (x : EuclideanSpace ℝ ι) :
    ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ log (∑ i, exp (β * y i))) x‖ ≤
      2 * β ^ 2 := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using by positivity
  rw [iteratedFDeriv_two_log_sum_exp_mul_apply, Fin.prod_univ_two]
  set Z := ∑ i, exp (β * x i)
  have hZ : 0 < Z := sum_exp_mul_pos β x
  -- Each average `∑ᵢ exp (β xᵢ) cᵢ / Z` of coordinates `|cᵢ| ≤ C` is at most `C`.
  have hw (c : ι → ℝ) (C : ℝ) (hc : ∀ i, |c i| ≤ C) : |∑ i, exp (β * x i) * c i| ≤ Z * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hc i) (exp_pos _).le
  have hm (k : Fin 2) (i : ι) : |m k i| ≤ ‖m k‖ := PiLp.norm_apply_le (m k) i
  have h₀ := hw (fun i ↦ m 0 i) ‖m 0‖ (hm 0)
  have h₁ := hw (fun i ↦ m 1 i) ‖m 1‖ (hm 1)
  have h₀₁ := hw (fun i ↦ m 0 i * m 1 i) (‖m 0‖ * ‖m 1‖) fun i ↦ by
    rw [abs_mul]
    exact mul_le_mul (hm 0 i) (hm 1 i) (abs_nonneg _) (norm_nonneg _)
  have e₁ : |(∑ i, exp (β * x i) * (m 0 i * m 1 i)) / Z| ≤ ‖m 0‖ * ‖m 1‖ := by
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ, mul_comm]
    exact h₀₁
  have e₂ : |(∑ i, exp (β * x i) * m 0 i) * (∑ i, exp (β * x i) * m 1 i) / Z ^ 2| ≤
      ‖m 0‖ * ‖m 1‖ := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hZ 2), div_le_iff₀ (pow_pos hZ 2)]
    calc _ ≤ (Z * ‖m 0‖) * (Z * ‖m 1‖) := mul_le_mul h₀ h₁ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc _ = β ^ 2 * |(∑ i, exp (β * x i) * (m 0 i * m 1 i)) / Z -
        (∑ i, exp (β * x i) * m 0 i) * (∑ i, exp (β * x i) * m 1 i) / Z ^ 2| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg β)]
    _ ≤ β ^ 2 * (‖m 0‖ * ‖m 1‖ + ‖m 0‖ * ‖m 1‖) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add e₁ e₂)
    _ = _ := by ring

end TauCeti
