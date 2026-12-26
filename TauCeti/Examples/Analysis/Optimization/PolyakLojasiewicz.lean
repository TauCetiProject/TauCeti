/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Optimization.GradientDescent.PolyakLojasiewicz
import TauCeti.Analysis.InnerProductSpace.SingularValues.Planar
import TauCeti.Analysis.Optimization.PolyakLojasiewicz.LeastSquares

/-!
# Examples of the Polyak–Łojasiewicz condition and gradient descent

The half square and a rank-one least-squares problem both have sharp modulus one.
The exponential has infimum zero but fails gradient domination for every positive modulus.

The least-squares objective `diagLeastSquares e` with matrix `diag(1,0)` and data `e 1` is
`1`-smooth with modulus `1`, so the linear rate of gradient descent with step `1` has factor `0`:
one step of gradient descent removes the first coordinate and reaches the infimum `1 / 2`.

The function `sqAddSinSq x = x ^ 2 + 3 * sin x ^ 2` on `ℝ` is `8`-smooth and not convex, but it
satisfies the Polyak–Łojasiewicz condition with modulus `1 / 32`, so gradient descent with step
`1 / 8` converges to its minimum `0` at the linear rate `1 - 1 / 256`.

Whenever the objective is not constant, the modulus is at most the smoothness constant, so for a
positive modulus `μ` the factor `1 - μ / K` of the step `1 / K` lies in `[0, 1)`.

## References

* H. Karimi, J. Nutini and M. Schmidt, *Linear convergence of gradient and
  proximal-gradient methods under the Polyak–Łojasiewicz condition*, ECML PKDD 2016,
  Section 2 (the function `x ^ 2 + 3 * sin x ^ 2`).
-/

public section

open TauCeti Matrix Set Real InnerProductSpace
open scoped Gradient NNReal

namespace TauCeti.Examples.PolyakLojasiewicz

/-- The normalization gives the half square sharp modulus one. -/
example {μ : ℝ} : PolyakLojasiewicz μ (fun x : ℝ ↦ x ^ 2 / 2) ↔ μ ≤ 1 := by
  have h := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).polyakLojasiewicz_leastSquares_iff 0 (μ := μ)
  rw [LinearMap.singularValues_eq_single_of_finrank_eq_one _ (by simp) (x := (1 : ℝ))
    (by simp)] at h
  simpa [Real.norm_eq_abs, sq_abs, Finsupp.single_apply, apply_ite] using h

/-- The exponential at `log μ` rules out gradient domination with positive modulus `μ`. -/
example {μ : ℝ} (hμ : 0 < μ) : ¬ PolyakLojasiewicz μ Real.exp := by
  intro h
  have hgap := h.le (Real.log μ)
  rw [gradient_eq_deriv', Real.deriv_exp, iInf, Real.range_exp, csInf_Ioi,
    Real.exp_log hμ, Real.norm_of_nonneg hμ.le] at hgap
  nlinarith [sq_pos_of_pos hμ]

/-- For a positive modulus and a nonconstant objective, the factor `1 - μ / K` of the linear rate
of gradient descent with step `1 / K` lies in `[0, 1)`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {μ : ℝ} {K : ℝ≥0} (hpl : PolyakLojasiewicz μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hμ : 0 < μ) {x y : E} (hxy : f y < f x) : 0 ≤ 1 - μ / K ∧ 1 - μ / K < 1 := by
  have hμK := hpl.le_of_lipschitzSmoothWith hf hxy
  have hK : (0 : ℝ) < K := hμ.trans_le hμK
  exact ⟨sub_nonneg.2 ((div_le_one hK).2 hμK), sub_lt_self 1 (div_pos hμ hK)⟩

section LeastSquares

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (e : OrthonormalBasis (Fin 2) ℝ E)

/-- The least-squares objective `‖A x - b‖ ^ 2 / 2` with matrix `A = diag(1,0)` in the
orthonormal basis `e` and data `b = e 1`. -/
noncomputable def diagLeastSquares (x : E) : ℝ :=
  ‖toLin e.toBasis e.toBasis (diagonal ![1, 0]) x - e 1‖ ^ 2 / 2

theorem diagLeastSquares_def (x : E) :
    diagLeastSquares e x = ‖toLin e.toBasis e.toBasis (diagonal ![1, 0]) x - e 1‖ ^ 2 / 2 :=
  (rfl)

/-- The matrix `diag(1,0)` in the basis `e` acts as the rank-one projection onto `e 0`. -/
private theorem diagLeastSquares_eq_rankOne :
    diagLeastSquares e = fun x ↦ ‖rankOne ℝ (e 0) (e 0) x - e 1‖ ^ 2 / 2 := by
  ext x
  rw [diagLeastSquares_def, Matrix.toLin_apply]
  simp [Fin.sum_univ_two, mulVec_diagonal, e.repr_apply_apply]

/-- In the coordinates of `e`, `diagLeastSquares e x = (⟪e 0, x⟫ ^ 2 + 1) / 2`. -/
theorem diagLeastSquares_apply (x : E) : diagLeastSquares e x = (⟪e 0, x⟫_ℝ ^ 2 + 1) / 2 := by
  simp only [diagLeastSquares_eq_rankOne, rankOne_apply]
  rw [norm_sub_sq_real]
  simp [norm_smul, real_inner_smul_left, e.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]

/-- The value `1 / 2` at `e 1`, half the squared norm of the residual of the data off the range,
is the least value of `diagLeastSquares e`. -/
theorem isLeast_diagLeastSquares : IsLeast (range (diagLeastSquares e)) (1 / 2) := by
  refine ⟨⟨e 1, ?_⟩, ?_⟩
  · simp [diagLeastSquares_apply, e.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
  · rintro _ ⟨x, rfl⟩
    rw [diagLeastSquares_apply]
    nlinarith [sq_nonneg ⟪e 0, x⟫_ℝ]

/-- The infimum of `diagLeastSquares e` is `1 / 2`, half the squared norm of the residual of the
data off the range. -/
@[simp]
theorem iInf_diagLeastSquares : ⨅ x, diagLeastSquares e x = 1 / 2 :=
  (isLeast_diagLeastSquares e).csInf_eq

variable [CompleteSpace E]

/-- The gradient of `diagLeastSquares e` at `x` is `⟪e 0, x⟫ • e 0`, the orthogonal projection of
`x` onto the first basis direction. -/
theorem hasGradientAt_diagLeastSquares (x : E) :
    HasGradientAt (diagLeastSquares e) (⟪e 0, x⟫_ℝ • e 0) x := by
  rw [diagLeastSquares_eq_rankOne]
  convert (rankOne ℝ (e 0) (e 0)).hasGradientAt_leastSquares (e 1) x using 1
  simp [inner_sub_right, real_inner_smul_right,
    e.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]

theorem gradient_diagLeastSquares (x : E) : ∇ (diagLeastSquares e) x = ⟪e 0, x⟫_ℝ • e 0 :=
  (hasGradientAt_diagLeastSquares e x).gradient

omit [CompleteSpace E] in
/-- The least-squares objective `diagLeastSquares e` is `1`-smooth. -/
theorem lipschitzSmoothWith_diagLeastSquares : LipschitzSmoothWith ℝ 1 (diagLeastSquares e) := by
  have := e.toBasis.finiteDimensional_of_finite
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine .of_lipschitzWith_gradient (fun x ↦ (hasGradientAt_diagLeastSquares e x).differentiableAt)
    ?_
  have hg : ∇ (diagLeastSquares e) = rankOne ℝ (e 0) (e 0) :=
    funext fun x ↦ by rw [gradient_diagLeastSquares, rankOne_apply]
  rw [hg]
  exact (rankOne ℝ (e 0) (e 0)).lipschitzWith_of_opNorm_le (by simp)

/-- One step of gradient descent with step `1` on `diagLeastSquares e` removes the first
coordinate. -/
theorem gradientDescent_diagLeastSquares_one (x₀ : E) :
    gradientDescent (diagLeastSquares e) 1 x₀ 1 = ⟪e 1, x₀⟫_ℝ • e 1 := by
  rw [gradientDescent_succ, gradientDescent_zero, gradientStep_def, gradient_diagLeastSquares,
    one_smul, sub_eq_iff_eq_add']
  simpa only [Fin.sum_univ_two] using (e.sum_repr' x₀).symm

/-- The first iterate of gradient descent with step `1` attains the infimum. -/
example (x₀ : E) :
    diagLeastSquares e (gradientDescent (diagLeastSquares e) 1 x₀ 1) =
      ⨅ x, diagLeastSquares e x := by
  rw [gradientDescent_diagLeastSquares_one, diagLeastSquares_apply, real_inner_smul_right,
    e.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), iInf_diagLeastSquares]
  norm_num

/-- The moduli of `diagLeastSquares e` are exactly the reals at most one: the only nonzero
singular value of `diag(1,0)` is one, and the residual at the minimum does not matter. -/
theorem polyakLojasiewicz_diagLeastSquares_iff {μ : ℝ} :
    PolyakLojasiewicz μ (diagLeastSquares e) ↔ μ ≤ 1 := by
  have := e.toBasis.finiteDimensional_of_finite
  unfold diagLeastSquares
  rw [LinearMap.polyakLojasiewicz_leastSquares_iff,
    singularValues_toLin_diagonal_fin_two e (by norm_num)]
  simp [Finsupp.single_apply, apply_ite]

/-- With `K = μ = 1` the linear rate of gradient descent has factor `0`, so every iterate after
the first attains the infimum `1 / 2`. -/
example (x₀ : E) (k : ℕ) :
    diagLeastSquares e (gradientDescent (diagLeastSquares e) 1 x₀ (k + 1)) = 1 / 2 := by
  have h := gradientDescent_polyakLojasiewicz_rate (lipschitzSmoothWith_diagLeastSquares e)
    ((polyakLojasiewicz_diagLeastSquares_iff e).2 le_rfl) x₀ (k + 1)
  norm_num at h
  exact le_antisymm (by simpa using h) ((isLeast_diagLeastSquares e).2 ⟨_, rfl⟩)

end LeastSquares

section SinSq

/-- The nonconvex function `x ^ 2 + 3 * sin x ^ 2` on `ℝ`. -/
noncomputable def sqAddSinSq (x : ℝ) : ℝ := x ^ 2 + 3 * sin x ^ 2

theorem sqAddSinSq_def (x : ℝ) : sqAddSinSq x = x ^ 2 + 3 * sin x ^ 2 := (rfl)

theorem hasDerivAt_sqAddSinSq (x : ℝ) :
    HasDerivAt sqAddSinSq (2 * x + 3 * sin (2 * x)) x := by
  have h := (hasDerivAt_pow 2 x).add (((hasDerivAt_sin x).pow 2).const_mul 3)
  convert h using 1
  · ext y
    simp [sqAddSinSq]
  · rw [sin_two_mul]
    norm_num

theorem gradient_sqAddSinSq : ∇ sqAddSinSq = fun x ↦ 2 * x + 3 * sin (2 * x) :=
  funext fun x ↦ by rw [gradient_eq_deriv', (hasDerivAt_sqAddSinSq x).deriv]

/-- The function `sqAddSinSq` is `8`-smooth: its derivative `2 * x + 3 * sin (2 * x)` is
`2 + 3 * 2`-Lipschitz since the sine is `1`-Lipschitz. -/
theorem lipschitzSmoothWith_sqAddSinSq : LipschitzSmoothWith ℝ 8 sqAddSinSq := by
  refine .of_lipschitzWith_gradient (fun x ↦ (hasDerivAt_sqAddSinSq x).differentiableAt) ?_
  rw [gradient_sqAddSinSq]
  have h₂ : LipschitzWith 2 (fun x : ℝ ↦ 2 * x) := (lipschitzWith_smul (2 : ℝ)).weaken (by simp)
  have h₃ : LipschitzWith 3 (fun x : ℝ ↦ 3 * x) := (lipschitzWith_smul (3 : ℝ)).weaken (by simp)
  exact (h₂.add (h₃.comp (lipschitzWith_sin.comp h₂))).weaken (by norm_num)

/-- The function `sqAddSinSq` is not convex: its value at `π / 2` exceeds the average of its
values at `0` and `π`. -/
theorem not_convexOn_sqAddSinSq : ¬ ConvexOn ℝ univ sqAddSinSq := by
  intro h
  have := h.2 (mem_univ 0) (mem_univ π) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [sqAddSinSq, smul_eq_mul, sin_zero] at this
  rw [show 1 / 2 * 0 + 1 / 2 * π = π / 2 by ring, sin_pi_div_two, sin_pi] at this
  nlinarith [pi_lt_d2, pi_pos]

/-- The least value of `sqAddSinSq` is `0`, attained at `0`. -/
theorem isLeast_sqAddSinSq : IsLeast (range sqAddSinSq) 0 :=
  ⟨⟨0, by simp [sqAddSinSq]⟩, by rintro _ ⟨x, rfl⟩; unfold sqAddSinSq; positivity⟩

@[simp]
theorem iInf_sqAddSinSq : ⨅ x, sqAddSinSq x = 0 :=
  isLeast_sqAddSinSq.csInf_eq

/-- Gradient domination for `sqAddSinSq` at nonnegative arguments:
`sqAddSinSq x / 16 ≤ (2 * x + 3 * sin (2 * x)) ^ 2`. -/
private theorem sqAddSinSq_div_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    sqAddSinSq x / 16 ≤ (2 * x + 3 * sin (2 * x)) ^ 2 := by
  unfold sqAddSinSq
  have hs := sin_sq_le_sq (x := x)
  have := sin_sq_le_one x
  -- On `[0, π / 2]` the term `sin (2 * x)` is nonnegative, on `[π / 2, 2]` it is at least
  -- `π - 2 * x`, and beyond `2` the term `2 * x` dominates.
  rcases le_or_gt x (π / 2) with h1 | h1
  · have : 0 ≤ sin (2 * x) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    nlinarith
  rcases le_or_gt x 2 with h2 | h2
  · have h := sin_le (x := 2 * x - π) (by linarith)
    rw [sin_sub_pi] at h
    have : 1 ≤ 2 * x + 3 * sin (2 * x) := by linarith [pi_gt_three]
    nlinarith
  · have h := neg_one_le_sin (2 * x)
    have : 1 ≤ 2 * x + 3 * sin (2 * x) := by linarith
    nlinarith

/-- The nonconvex function `sqAddSinSq` satisfies the Polyak–Łojasiewicz condition with modulus
`1 / 32`. -/
theorem polyakLojasiewicz_sqAddSinSq : PolyakLojasiewicz (1 / 32) sqAddSinSq := by
  refine ⟨⟨0, isLeast_sqAddSinSq.2⟩, fun x ↦ ?_⟩
  rw [iInf_sqAddSinSq, gradient_sqAddSinSq, Real.norm_eq_abs, sq_abs]
  rcases le_total 0 x with hx | hx
  · linarith [sqAddSinSq_div_le_of_nonneg hx]
  · have h := sqAddSinSq_div_le_of_nonneg (neg_nonneg.2 hx)
    simp only [sqAddSinSq, mul_neg, sin_neg, neg_sq] at h ⊢
    nlinarith

/-- Gradient descent with step `1 / 8` on `sqAddSinSq` converges to the minimum `0` at the linear
rate `1 - 1 / 256`. -/
example (x₀ : ℝ) (k : ℕ) :
    sqAddSinSq (gradientDescent sqAddSinSq (1 / 8) x₀ k) ≤ (1 - 1 / 256) ^ k * sqAddSinSq x₀ := by
  have h := gradientDescent_polyakLojasiewicz_rate lipschitzSmoothWith_sqAddSinSq
    polyakLojasiewicz_sqAddSinSq x₀ k
  rw [iInf_sqAddSinSq] at h
  norm_num at h ⊢
  exact h

end SinSq

end TauCeti.Examples.PolyakLojasiewicz
