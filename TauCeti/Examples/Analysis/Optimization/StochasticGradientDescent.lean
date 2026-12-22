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
`M` or `-M` almost surely, independent of the past and centred (Rademacher noise of amplitude
`M`), the conditional variance of the oracle is exactly `M ^ 2`, and

`E[x (n + 1) ^ 2 | ℱ n] = (1 - η n) ^ 2 * x n ^ 2 + η n ^ 2 * M ^ 2`.

For `M = 1` this is `(1 - η n) ^ 2 * x n ^ 2 + η n ^ 2`. The one-step bound for smooth functions is
an equality here, while the one for convex functions at the minimizer `0` is the exact value plus
`η n * x n ^ 2`, an overestimate when `0 ≤ η n`. After a step of size `η n ≠ 0` the second moment
of the iterate is at least `η n ^ 2 * M ^ 2`, however small `x n` is: for a fixed nonzero step,
unbiasedness alone gives no upper bound on the next second moment that is independent of the
noise amplitude `M`.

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
example [SigmaFiniteFiltration P ℱ] (h : IsSGD ℱ P f η 0 x g) (n : ℕ) :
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

/-- The half square on `ℝ` is `1`-smooth, the constant `K = 1` of the one-step bound below; its
gradient is the identity by `TauCeti.gradient_sq_div_two`. -/
example : LipschitzSmoothWith ℝ 1 fun x : ℝ ↦ x ^ 2 / 2 :=
  .of_lipschitzWith_gradient (by fun_prop) <| by
    rw [gradient_sq_div_two]
    exact LipschitzWith.id

section Rademacher

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m₀} {η : ℕ → ℝ} {M : ℝ} {x ξ : ℕ → Ω → ℝ}

/-- **Rademacher noise.** Let `ξ n` take almost surely the values `M` and `-M`, be revealed at
time `n + 1`, be independent of the past `ℱ n` and have mean `0`. Then
`x (n + 1) = x n - η n * (x n + ξ n)` is stochastic gradient descent on the half square, with
variance bound `σ = M`. -/
theorem isSGD_sq_div_two (hx₀ : StronglyMeasurable[ℱ 0] (x 0)) (hx : MemLp (x 0) 2 P)
    (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n * (x n ω + ξ n ω))
    (hξ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hpm : ∀ n, ∀ᵐ ω ∂P, ξ n ω = M ∨ ξ n ω = -M)
    (hind : ∀ n, Indep ((borel ℝ).comap (ξ n)) (ℱ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0) :
    IsSGD ℱ P (fun x ↦ x ^ 2 / 2) η M x fun n ω ↦ x n ω + ξ n ω := by
  have hsq (n : ℕ) : (fun ω ↦ ξ n ω ^ 2) =ᵐ[P] fun _ ↦ M ^ 2 :=
    (hpm n).mono fun _ h ↦ sq_eq_sq_iff_eq_or_eq_neg.mpr h
  have h := IsSGD.of_indep_noise (K := 1) (f := fun x : ℝ ↦ x ^ 2 / 2) (η := η) (σ := M)
    (by rw [gradient_sq_div_two]; exact LipschitzWith.id) hx₀ hx (fun n ω ↦ by simp [hstep]) hξ
    (fun n ↦ (memLp_two_iff_integrable_sq ((hξ n).mono (ℱ.le _)).aestronglyMeasurable).2 <|
      (integrable_const _).congr (hsq n).symm)
    hind hmean (fun n ↦ by simp [integral_congr_ae (hsq n)])
  simpa using h

/-- The conditional variance of the Rademacher oracle is exactly `M ^ 2`, so `M ^ 2` is the
smallest admissible value of `σ ^ 2`: if the same process is stochastic gradient descent with
variance bound `σ`, then `M ^ 2 ≤ σ ^ 2`. -/
example {σ : ℝ} (hpm : ∀ n, ∀ᵐ ω ∂P, ξ n ω = M ∨ ξ n ω = -M)
    (h : IsSGD ℱ P (fun x ↦ x ^ 2 / 2) η σ x fun n ω ↦ x n ω + ξ n ω) (n : ℕ) :
    M ^ 2 ≤ σ ^ 2 := by
  have hv : (fun ω ↦ ‖x n ω + ξ n ω - ∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2) =ᵐ[P]
      fun _ ↦ M ^ 2 :=
    (hpm n).mono fun _ h ↦ by simp [sq_eq_sq_iff_eq_or_eq_neg.mpr h]
  have h' := (condExp_congr_ae hv).symm.trans_le (h.variance n)
  rw [condExp_const (ℱ.le n)] at h'
  exact h'.exists.choose_spec

variable (hx₀ : StronglyMeasurable[ℱ 0] (x 0)) (hx : MemLp (x 0) 2 P)
  (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n * (x n ω + ξ n ω))
  (hξ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hpm : ∀ n, ∀ᵐ ω ∂P, ξ n ω = M ∨ ξ n ω = -M)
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
  have hv : (fun ω ↦ ‖x n ω + ξ n ω - ∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2) =ᵐ[P]
      fun _ ↦ M ^ 2 :=
    (hpm n).mono fun _ h ↦ by simp [sq_eq_sq_iff_eq_or_eq_neg.mpr h]
  rw [hl] at hsplit
  filter_upwards [hsplit, condExp_congr_ae (m := ℱ n) hv] with ω hω hv'
  rw [hω, hv', condExp_const (ℱ.le n), gradient_sq_div_two, id, Real.norm_eq_abs, sq_abs,
    smul_eq_mul]
  ring

omit hpm in
/-- For `M = 1`, uniform noise on `{-1, 1}`, the conditional second moment is
`(1 - η n) ^ 2 * x n ^ 2 + η n ^ 2`. -/
example (hpm : ∀ n, ∀ᵐ ω ∂P, ξ n ω = 1 ∨ ξ n ω = -1) (n : ℕ) :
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
minimizer `u = 0` with `σ = M`, is the exact conditional second moment on the half square with
Rademacher noise plus `η n * x n ^ 2`, an overestimate when `0 ≤ η n`. The bound uses only the
tangent inequality `f u ≥ f (x n) + ⟪∇ f (x n), u - x n⟫`, which here is strict by `x n ^ 2 / 2`
when `x n ≠ 0`. -/
example (n : ℕ) :
    P[fun ω ↦ ‖x (n + 1) ω - 0‖ ^ 2 | ℱ n] =ᵐ[P] fun ω ↦
      ‖x n ω - 0‖ ^ 2 - 2 * η n * (x n ω ^ 2 / 2 - 0 ^ 2 / 2) +
        η n ^ 2 * (‖∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2 + M ^ 2) - η n * x n ω ^ 2 := by
  simp only [sub_zero, Real.norm_eq_abs, sq_abs]
  filter_upwards [condExp_sq_succ hx₀ hx hstep hξ hpm hind hmean n] with ω hω
  rw [hω, gradient_sq_div_two, id]
  ring

/-- **Unbiasedness alone is not enough.** After a step of size `η n`, the second moment of the
iterate is `(1 - η n) ^ 2 * E[x n ^ 2] + η n ^ 2 * M ^ 2`, so it is at least `η n ^ 2 * M ^ 2`:
for a fixed nonzero step, unbiasedness alone gives no upper bound on the next second moment that
is independent of the noise amplitude `M`, although every oracle is unbiased. -/
example (n : ℕ) :
    ∫ ω, x (n + 1) ω ^ 2 ∂P = (1 - η n) ^ 2 * ∫ ω, x n ω ^ 2 ∂P + η n ^ 2 * M ^ 2 ∧
      η n ^ 2 * M ^ 2 ≤ ∫ ω, x (n + 1) ω ^ 2 ∂P := by
  have h := isSGD_sq_div_two hx₀ hx hstep hξ hpm hind hmean
  have hi : Integrable (fun ω ↦ x n ω ^ 2) P := (h.memLp_iterate hx n).integrable_sq
  have he : ∫ ω, x (n + 1) ω ^ 2 ∂P = (1 - η n) ^ 2 * ∫ ω, x n ω ^ 2 ∂P + η n ^ 2 * M ^ 2 := by
    rw [← integral_condExp (ℱ.le n), integral_congr_ae (condExp_sq_succ hx₀ hx hstep hξ hpm hind
      hmean n), integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  refine ⟨he, he ▸ le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) ?_)⟩
  exact integral_nonneg fun _ ↦ sq_nonneg _

end Rademacher

end TauCeti.Examples.StochasticGradientDescent
