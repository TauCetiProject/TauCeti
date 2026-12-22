/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.StochasticGradientDescent
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.Gradient

/-!
# Examples of the one-step bounds of stochastic gradient descent

With variance bound `σ = 0` stochastic gradient descent is gradient descent: the oracle is almost
surely the gradient, every step is almost surely a gradient step, and conversely gradient descent
is stochastic gradient descent with `σ = 0`. On it the one-step bound for smooth functions is the
sufficient decrease of a gradient step.

On the half square `x ↦ x ^ 2 / 2` on `ℝ`, with the oracle `x n + ξ n` for noise `ξ n` equal to
`M` or `-M`, independent of the past and centred (Rademacher noise of amplitude `M`), the
conditional variance of the oracle is exactly `M ^ 2`, and

`E[x (n + 1) ^ 2 | ℱ n] = (1 - η n) ^ 2 * x n ^ 2 + η n ^ 2 * M ^ 2`.

For `M = 1` this is `(1 - η n) ^ 2 * x n ^ 2 + η n ^ 2`. The one-step bound for smooth functions is
an equality here, while the one for convex functions at the minimizer `0` exceeds the exact value
by `η n * x n ^ 2`. After a step of size `η n ≠ 0` the second moment of the iterate is at least
`η n ^ 2 * M ^ 2`, however small `x n` is: unbiased noise of large amplitude defeats the method.

All declarations are in the namespace `TauCeti.Examples.StochasticGradientDescent`.

## References

* L. Bottou, F. E. Curtis and J. Nocedal, *Optimization methods for large-scale machine learning*,
  SIAM Rev. 60 (2018), 223–311, Lemmas 4.2 and 4.4.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped Gradient NNReal

namespace TauCeti.Examples.StochasticGradientDescent

/-! ### Variance zero -/

section VarianceZero

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀} {f : E → ℝ} {K : ℝ≥0}
  {η : ℕ → ℝ} {x g : ℕ → Ω → E}

/-- With `σ = 0`, every step of stochastic gradient descent is almost surely a gradient step. -/
example [IsFiniteMeasure P] (h : IsSGD ℱ P f η 0 x g) (n : ℕ) :
    x (n + 1) =ᵐ[P] fun ω ↦ gradientStep f (η n) (x n ω) := by
  filter_upwards [h.oracle_ae_eq_gradient n] with ω hω
  rw [h.step, hω, gradientStep_def]

/-- Gradient descent with a constant step size is stochastic gradient descent with `σ = 0`. -/
example [IsFiniteMeasure P] (η : ℝ) (x₀ : E) :
    IsSGD ℱ P f (fun _ ↦ η) 0 (fun n _ ↦ gradientDescent f η x₀ n)
      fun n _ ↦ ∇ f (gradientDescent f η x₀ n) :=
  .of_deterministic fun n ↦ by rw [gradientDescent_succ, gradientStep_def]

/-- With `σ = 0`, the one-step bound for smooth functions is the sufficient decrease of a gradient
step: applied to the deterministic iteration started at `y` on a probability space, it gives
`f (y - η • ∇ f y) ≤ f y - η * (1 - K * η / 2) * ‖∇ f y‖ ^ 2`. -/
example [IsProbabilityMeasure P] (hf : LipschitzSmoothWith ℝ K f) (η : ℝ) (y : E) :
    f (y - η • ∇ f y) ≤ f y - η * (1 - K * η / 2) * ‖∇ f y‖ ^ 2 := by
  have h : IsSGD ℱ P f (fun _ ↦ η) 0 (fun n _ ↦ gradientDescent f η y n)
      fun n _ ↦ ∇ f (gradientDescent f η y n) :=
    .of_deterministic fun n ↦ by rw [gradientDescent_succ, gradientStep_def]
  have hb := h.condExp_apply_succ_le hf (by rw [gradientDescent_zero]; exact memLp_const y) 0
  rw [condExp_const (ℱ.le 0)] at hb
  obtain ⟨_, hω⟩ := hb.exists
  simpa [gradientDescent_succ, gradientStep_def] using hω

end VarianceZero

/-! ### The half square with Rademacher noise -/

/-- The gradient of the half square `x ↦ x ^ 2 / 2` on `ℝ` is the identity. -/
theorem gradient_sq_div_two : ∇ (fun x : ℝ ↦ x ^ 2 / 2) = id := by
  funext y
  simpa [Real.norm_eq_abs, sq_abs, div_eq_inv_mul] using gradient_mul_norm_sq_add (E := ℝ) 1 0 y

/-- The half square on `ℝ` is `1`-smooth, the constant `K = 1` of the one-step bound below. -/
example : LipschitzSmoothWith ℝ 1 fun x : ℝ ↦ x ^ 2 / 2 :=
  .of_lipschitzWith_gradient (by fun_prop) <| by
    rw [gradient_sq_div_two]
    exact LipschitzWith.id

section Rademacher

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m₀} {η : ℕ → ℝ} {M : ℝ} {x ξ : ℕ → Ω → ℝ}

/-- **Rademacher noise.** Let `ξ n` take the values `M` and `-M`, be revealed at time `n + 1`,
be independent of the past `ℱ n` and have mean `0`. Then
`x (n + 1) = x n - η n * (x n + ξ n)` is stochastic gradient descent on the half square, with
variance bound `σ = M`. -/
theorem isSGD_sq_div_two (hx₀ : StronglyMeasurable[ℱ 0] (x 0)) (hx : MemLp (x 0) 2 P)
    (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n * (x n ω + ξ n ω))
    (hξ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hpm : ∀ n ω, ξ n ω = M ∨ ξ n ω = -M)
    (hind : ∀ n, Indep ((borel ℝ).comap (ξ n)) (ℱ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0) :
    IsSGD ℱ P (fun x ↦ x ^ 2 / 2) η M x fun n ω ↦ x n ω + ξ n ω := by
  have hsq (n : ℕ) : (fun ω ↦ ‖ξ n ω‖ ^ 2) = fun _ ↦ M ^ 2 := funext fun ω ↦ by
    rcases hpm n ω with h | h <;> simp [h]
  have h := IsSGD.of_indep_noise (K := 1) (f := fun x : ℝ ↦ x ^ 2 / 2) (η := η) (σ := M)
    (by rw [gradient_sq_div_two]; exact LipschitzWith.id) hx₀ hx
    (fun n ω ↦ by simp [gradient_sq_div_two, hstep]) hξ
    (fun n ↦ .of_bound ((hξ n).mono (ℱ.le _)).aestronglyMeasurable |M| <| .of_forall fun ω ↦ by
      rcases hpm n ω with h | h <;> simp [h])
    hind hmean (fun n ↦ by rw [hsq, integral_const]; simp)
  simpa [gradient_sq_div_two] using h

/-- The conditional variance of the Rademacher oracle is exactly `M ^ 2`, so `σ = M` is the
smallest admissible variance bound: if the same process is stochastic gradient descent with
variance bound `σ`, then `M ^ 2 ≤ σ ^ 2`. -/
example {σ : ℝ} (hpm : ∀ n ω, ξ n ω = M ∨ ξ n ω = -M)
    (h : IsSGD ℱ P (fun x ↦ x ^ 2 / 2) η σ x fun n ω ↦ x n ω + ξ n ω) (n : ℕ) :
    M ^ 2 ≤ σ ^ 2 := by
  have hv : (fun ω ↦ ‖x n ω + ξ n ω - ∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2) = fun _ ↦ M ^ 2 :=
    funext fun ω ↦ by rcases hpm n ω with h | h <;> simp [gradient_sq_div_two, h]
  have h' := h.variance n
  rw [hv, condExp_const (ℱ.le n)] at h'
  exact h'.exists.choose_spec

variable (hx₀ : StronglyMeasurable[ℱ 0] (x 0)) (hx : MemLp (x 0) 2 P)
  (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n * (x n ω + ξ n ω))
  (hξ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hpm : ∀ n ω, ξ n ω = M ∨ ξ n ω = -M)
  (hind : ∀ n, Indep ((borel ℝ).comap (ξ n)) (ℱ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0)
include hx₀ hx hstep hξ hpm hind hmean

/-- **The exact conditional second moment.** With Rademacher noise of amplitude `M`,
`E[x (n + 1) ^ 2 | ℱ n] = (1 - η n) ^ 2 * x n ^ 2 + η n ^ 2 * M ^ 2`. -/
theorem condExp_sq_succ (n : ℕ) :
    P[fun ω ↦ x (n + 1) ω ^ 2 | ℱ n] =ᵐ[P]
      fun ω ↦ (1 - η n) ^ 2 * x n ω ^ 2 + η n ^ 2 * M ^ 2 := by
  have h := isSGD_sq_div_two hx₀ hx hstep hξ hpm hind hmean
  have hsplit := h.condExp_norm_sub_smul_oracle_sq n (h.adapted n).aestronglyMeasurable
    (h.memLp_iterate hx n) (η n)
  have hl : (fun ω ↦ ‖x n ω - η n • (x n ω + ξ n ω)‖ ^ 2) = fun ω ↦ x (n + 1) ω ^ 2 :=
    funext fun ω ↦ by simp [hstep]
  have hv : (fun ω ↦ ‖x n ω + ξ n ω - ∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2) =
      fun _ ↦ M ^ 2 :=
    funext fun ω ↦ by rcases hpm n ω with h | h <;> simp [gradient_sq_div_two, h]
  rw [hl, hv, condExp_const (ℱ.le n)] at hsplit
  filter_upwards [hsplit] with ω hω
  rw [hω, gradient_sq_div_two, id, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  ring

omit hpm in
/-- For `M = 1`, uniform noise on `{-1, 1}`, the conditional second moment is
`(1 - η n) ^ 2 * x n ^ 2 + η n ^ 2`. -/
example (hpm : ∀ n ω, ξ n ω = 1 ∨ ξ n ω = -1) (n : ℕ) :
    P[fun ω ↦ x (n + 1) ω ^ 2 | ℱ n] =ᵐ[P] fun ω ↦ (1 - η n) ^ 2 * x n ω ^ 2 + η n ^ 2 := by
  simpa using condExp_sq_succ hx₀ hx hstep hξ hpm hind hmean n

/-- The one-step bound for smooth functions, `TauCeti.IsSGD.condExp_apply_succ_le` with `K = 1`
and `σ = M`, is an equality on the half square with Rademacher noise. -/
example (n : ℕ) :
    P[fun ω ↦ x (n + 1) ω ^ 2 / 2 | ℱ n] =ᵐ[P] fun ω ↦
      x n ω ^ 2 / 2 - η n * (1 - 1 * η n / 2) *
        ‖∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2 + 1 * η n ^ 2 * M ^ 2 / 2 := by
  have hhalf : (fun ω ↦ x (n + 1) ω ^ 2 / 2) = (2⁻¹ : ℝ) • fun ω ↦ x (n + 1) ω ^ 2 :=
    funext fun ω ↦ by simp [div_eq_inv_mul]
  rw [hhalf]
  filter_upwards [condExp_smul (μ := P) (2⁻¹ : ℝ) (fun ω ↦ x (n + 1) ω ^ 2) (ℱ n),
    condExp_sq_succ hx₀ hx hstep hξ hpm hind hmean n] with ω h₁ h₂
  simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at h₁
  rw [h₁, h₂, gradient_sq_div_two, id, Real.norm_eq_abs, sq_abs]
  ring

/-- The one-step bound for convex functions, `TauCeti.IsSGD.condExp_norm_succ_sub_sq_le` at the
minimizer `u = 0` with `σ = M`, exceeds the exact conditional second moment on the half square with
Rademacher noise by `η n * x n ^ 2`. The bound uses only the tangent inequality
`f u ≥ f (x n) + ⟪∇ f (x n), u - x n⟫`, which here is strict by `x n ^ 2 / 2` when `x n ≠ 0`. -/
example (n : ℕ) :
    P[fun ω ↦ ‖x (n + 1) ω - 0‖ ^ 2 | ℱ n] =ᵐ[P] fun ω ↦
      ‖x n ω - 0‖ ^ 2 - 2 * η n * (x n ω ^ 2 / 2 - 0 ^ 2 / 2) +
        η n ^ 2 * (‖∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2 + M ^ 2) - η n * x n ω ^ 2 := by
  simp only [sub_zero, Real.norm_eq_abs, sq_abs]
  filter_upwards [condExp_sq_succ hx₀ hx hstep hξ hpm hind hmean n] with ω hω
  rw [hω, gradient_sq_div_two, id]
  ring

/-- **Unbiasedness alone is not enough.** After a step of size `η n`, the second moment of the
iterate is `(1 - η n) ^ 2 * E[x n ^ 2] + η n ^ 2 * M ^ 2`, so it is at least `η n ^ 2 * M ^ 2`,
which grows like `M ^ 2` although every oracle is unbiased. -/
example (n : ℕ) :
    ∫ ω, x (n + 1) ω ^ 2 ∂P = (1 - η n) ^ 2 * ∫ ω, x n ω ^ 2 ∂P + η n ^ 2 * M ^ 2 ∧
      η n ^ 2 * M ^ 2 ≤ ∫ ω, x (n + 1) ω ^ 2 ∂P := by
  have h := isSGD_sq_div_two hx₀ hx hstep hξ hpm hind hmean
  have hi : Integrable (fun ω ↦ x n ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using (h.memLp_iterate hx n).integrable_norm_pow two_ne_zero
  have he : ∫ ω, x (n + 1) ω ^ 2 ∂P = (1 - η n) ^ 2 * ∫ ω, x n ω ^ 2 ∂P + η n ^ 2 * M ^ 2 := by
    rw [← integral_condExp (ℱ.le n), integral_congr_ae (condExp_sq_succ hx₀ hx hstep hξ hpm hind
      hmean n), integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  refine ⟨he, he ▸ le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) ?_)⟩
  exact integral_nonneg fun _ ↦ sq_nonneg _

end Rademacher

end TauCeti.Examples.StochasticGradientDescent
