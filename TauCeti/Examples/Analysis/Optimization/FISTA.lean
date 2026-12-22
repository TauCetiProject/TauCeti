/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Optimization.FISTA.ConstantMomentum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Optimization.FISTA.Basic

/-!
# Examples of FISTA

The first values of the FISTA momentum, the equality case `t₁ = 1` of its growth bound, and
Nesterov's accelerated gradient method and constant-momentum scheme on the half square with step
size `1`, which reach the minimizer `0` in one step and stay there.

For Nesterov's constant-momentum scheme with step size `η = 1 / K` on a `μ`-strongly convex,
`K`-smooth function, the momentum is `(√κ - 1) / (√κ + 1)` and the rate factor is `1 - 1 / √κ`,
for the condition number `κ = K / μ`. When `κ = 1` the momentum is `0`, the scheme is gradient
descent with step size `1 / μ`, and every iterate after the start is a minimizer.

The diagonal quadratic `∑ i, d i * x i ^ 2 / 2` on `EuclideanSpace ℝ ι`
(`TauCeti.Examples.FISTA.diagQuad`) is `μ`-strongly convex when every `d i ≥ μ` and `K`-smooth
when every `|d i| ≤ K`, and gradient descent multiplies its coordinates by `1 - η * d i`. On
`(x₀ ^ 2 + 100 * x₁ ^ 2) / 2`, with `μ = 1`, `K = 100` and `κ = 100`, the constant-momentum
scheme has momentum `9 / 11` and the rate factor `9 / 10`, against the factor `1 - 1 / κ = 99 / 100`
of gradient descent with the same step size. From the first axis vector, the objective along
gradient descent is exactly `(99 / 100) ^ (2 * k) / 2`, and from step `9` on it is strictly larger
than the objective along the constant-momentum scheme.

## References

* A. Beck, *First-order methods in optimization*, SIAM, 2017, Theorem 10.42.
* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.2.3 with
  the constant step scheme (2.2.22).
-/

open TauCeti
open scoped NNReal Gradient

/-- The second momentum is the golden ratio. -/
example : fistaMomentum 2 = (1 + √5) / 2 := by
  rw [fistaMomentum_succ, fistaMomentum_one]
  norm_num

/-- The third momentum. -/
example : fistaMomentum 3 = (1 + √(7 + 2 * √5)) / 2 := by
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [fistaMomentum_succ, fistaMomentum_succ, fistaMomentum_one]
  congr 3
  norm_num
  linear_combination h5

/-- The growth bound `(k + 1) / 2 ≤ t_k` is an equality at `k = 1`. -/
example : ((1 : ℕ) + 1 : ℝ) / 2 = fistaMomentum 1 := by
  norm_num

/-- On the half square, the gradient step with step size `1` sends every point to the
minimizer `0`, so every iterate of Nesterov's accelerated gradient method after the start is `0`. -/
example (x₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (fista (gradientStep (fun x : ℝ ↦ x ^ 2 / 2) 1) x₀ k).1 = 0 := by
  have hstep (x : ℝ) : gradientStep (fun x : ℝ ↦ x ^ 2 / 2) 1 x = 0 := by
    have h : HasGradientAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).hasGradientAt'
    rw [gradientStep_def, h.gradient]
    simp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [fista_succ_fst, hstep]

/-- The half square is `1`-strongly convex and `1`-smooth. With step size `η = 1` and modulus
`μ = 1` the rate factor `1 - √(η * μ)` of Nesterov's constant-momentum scheme is `0`, and indeed
every iterate after the start is the minimizer `0`. -/
example (x₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (fistaConstantMomentum (gradientStep (fun x : ℝ ↦ x ^ 2 / 2) 1)
      ((1 - √(1 * 1)) / (1 + √(1 * 1))) x₀ k).1 = 0 := by
  have hstep (x : ℝ) : gradientStep (fun x : ℝ ↦ x ^ 2 / 2) 1 x = 0 := by
    have h : HasGradientAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).hasGradientAt'
    rw [gradientStep_def, h.gradient]
    simp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [fistaConstantMomentum_succ_fst, hstep]

/-! ### The condition number in Nesterov's constant-momentum scheme -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- With the step size `η = 1 / K` and `0 < μ`, `0 < K`, the parameter `√(η * μ)` of the
constant-momentum scheme is `1 / √κ` for the condition number `κ = K / μ`: the momentum is
`(√κ - 1) / (√κ + 1)` and the rate factor is `1 - 1 / √κ`. -/
example {μ K : ℝ} (hμ : 0 < μ) (hK : 0 < K) :
    (1 - √(1 / K * μ)) / (1 + √(1 / K * μ)) = (√(K / μ) - 1) / (√(K / μ) + 1) ∧
      1 - √(1 / K * μ) = 1 - 1 / √(K / μ) := by
  have hs : √(1 / K * μ) = 1 / √(K / μ) := by
    rw [one_div_mul_eq_div, ← one_div_div K μ, Real.sqrt_div' 1 (div_pos hK hμ).le, Real.sqrt_one]
  refine ⟨?_, by rw [hs]⟩
  rw [hs]
  field_simp

/-- When `κ = 1`, that is `K = μ`, the momentum `q` of the constant-momentum scheme with step size
`η = 1 / μ` is `0`, so the scheme is gradient descent with step size `1 / μ`, and its rate factor
`1 - √(η * μ)` is `0`: every iterate after the start minimizes `f`. -/
example [CompleteSpace E] {μ : ℝ≥0} (hμ : 0 < μ) {f : E → ℝ}
    (hs : StrongConvexOn Set.univ (μ : ℝ) f) (hf : LipschitzSmoothWith ℝ μ f) (x₀ : E) {k : ℕ}
    (hk : 1 ≤ k) :
    (1 - √(1 / (μ : ℝ) * μ)) / (1 + √(1 / (μ : ℝ) * μ)) = 0 ∧
      (fistaConstantMomentum (gradientStep f (1 / μ)) 0 x₀ k).1 =
        gradientDescent f (1 / μ) x₀ k ∧
      ∀ u, f (fistaConstantMomentum (gradientStep f (1 / μ)) 0 x₀ k).1 ≤ f u := by
  have hμ' : (μ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hμ.ne'
  have h1 : √(1 / (μ : ℝ) * μ) = 1 := by rw [one_div_mul_cancel hμ', Real.sqrt_one]
  refine ⟨by rw [h1]; norm_num, by rw [fistaConstantMomentum_zero_momentum_fst,
    gradientDescent_def], fun u ↦ ?_⟩
  have h := hs.fistaConstantMomentum_gradientStep_rate hf μ.coe_nonneg
    (one_div_pos.2 (NNReal.coe_pos.2 hμ)) (one_div_mul_cancel hμ').le x₀ u k
  rw [h1, sub_self, div_eq_zero_iff.2 (Or.inl rfl), zero_pow (by omega), zero_mul] at h
  linarith

public section

namespace TauCeti.Examples.FISTA

/-! ### Diagonal quadratics -/

variable {ι : Type*} [Fintype ι]

/-- The diagonal quadratic `∑ i, d i * x i ^ 2 / 2` on `EuclideanSpace ℝ ι`. -/
noncomputable def diagQuad (d : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ := ∑ i, d i * x i ^ 2 / 2

theorem diagQuad_apply (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    diagQuad d x = ∑ i, d i * x i ^ 2 / 2 :=
  (rfl)

/-- The gradient of `diagQuad d` at `x` has coordinates `d i * x i`. -/
theorem hasGradientAt_diagQuad (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (diagQuad d) (WithLp.toLp 2 fun i ↦ d i * x i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h (i : ι) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).pow 2).const_mul (d i / 2)
  convert HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ h i using 1
  · funext y
    simp only [diagQuad_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
    ring
  · ext v
    simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, PiLp.proj_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
      sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
    ring

theorem gradient_diagQuad (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ∇ (diagQuad d) x = WithLp.toLp 2 fun i ↦ d i * x i :=
  (hasGradientAt_diagQuad d x).gradient

/-- A gradient step of size `η` on `diagQuad d` multiplies the coordinate `i` by `1 - η * d i`. -/
theorem gradientStep_diagQuad (d : ι → ℝ) (η : ℝ) (x : EuclideanSpace ℝ ι) :
    gradientStep (diagQuad d) η x = WithLp.toLp 2 fun i ↦ (1 - η * d i) * x i := by
  rw [gradientStep_def, gradient_diagQuad]
  ext i
  simp
  ring

/-- The iterates of gradient descent with step size `η` on `diagQuad d`. -/
theorem gradientDescent_diagQuad (d : ι → ℝ) (η : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    gradientDescent (diagQuad d) η x₀ k = WithLp.toLp 2 fun i ↦ (1 - η * d i) ^ k * x₀ i := by
  induction k with
  | zero => ext i; simp
  | succ k ih =>
    rw [gradientDescent_succ, ih, gradientStep_diagQuad]
    ext i
    simp [pow_succ]
    ring

/-- If every entry of `d` is at least `μ`, then `diagQuad d` is `μ`-strongly convex. -/
theorem strongConvexOn_diagQuad {d : ι → ℝ} {μ : ℝ} (hd : ∀ i, μ ≤ d i) :
    StrongConvexOn Set.univ μ (diagQuad d) := by
  rw [strongConvexOn_iff_convex]
  have h : (fun x ↦ diagQuad d x - μ / 2 * ‖x‖ ^ 2) =
      fun x ↦ ∑ i ∈ Finset.univ, ((d i - μ) / 2) •
        (fun t : ℝ ↦ t ^ 2) (EuclideanSpace.proj (𝕜 := ℝ) i x) := by
    funext x
    simp only [diagQuad_apply, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
    ring
  rw [h]
  exact convexOn_sum convex_univ fun i _ ↦ ((Even.convexOn_pow even_two).comp_linearMap
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ)).smul
    (div_nonneg (sub_nonneg.2 (hd i)) zero_le_two)

/-- If every entry of `d` has absolute value at most `K`, then `diagQuad d` is `K`-smooth. -/
theorem lipschitzSmoothWith_diagQuad {d : ι → ℝ} {K : ℝ≥0} (hd : ∀ i, |d i| ≤ K) :
    LipschitzSmoothWith ℝ K (diagQuad d) := by
  refine .of_lipschitzWith_gradient (fun x ↦ (hasGradientAt_diagQuad d x).differentiableAt)
    (lipschitzWith_iff_norm_sub_le.2 fun x y ↦ ?_)
  rw [gradient_diagQuad, gradient_diagQuad]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : d i ^ 2 ≤ (K : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  simp only [WithLp.ofLp_sub, Pi.sub_apply, ← mul_sub, mul_pow]
  exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

@[simp]
theorem diagQuad_zero (d : ι → ℝ) : diagQuad d 0 = 0 := by
  simp [diagQuad_apply]

/-- For nonnegative entries, `0` minimizes `diagQuad d`. -/
theorem diagQuad_zero_le {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (y : EuclideanSpace ℝ ι) :
    diagQuad d 0 ≤ diagQuad d y := by
  rw [diagQuad_zero, diagQuad_apply]
  exact Finset.sum_nonneg fun i _ ↦ by have := hd i; positivity

/-! ### Nesterov's constant-momentum scheme on `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2` -/

/-- `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2` is `1`-strongly convex. -/
theorem strongConvexOn_diagQuad_one_hundred :
    StrongConvexOn Set.univ 1 (diagQuad ![(1 : ℝ), 100]) :=
  strongConvexOn_diagQuad fun i ↦ by fin_cases i <;> norm_num

/-- `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2` is `100`-smooth. -/
theorem lipschitzSmoothWith_diagQuad_one_hundred :
    LipschitzSmoothWith ℝ 100 (diagQuad ![(1 : ℝ), 100]) :=
  lipschitzSmoothWith_diagQuad fun i ↦ by fin_cases i <;> norm_num

/-- On `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2`, with `η = 1 / 100`, the momentum of the constant-momentum
scheme is `9 / 11` and its rate factor is `9 / 10`: the objective after `k` steps is at most
`(9 / 10) ^ k` times `f x₀ + ‖x₀‖ ^ 2 / 2`. -/
theorem diagQuad_fistaConstantMomentum_one_hundred_le (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    diagQuad ![1, 100]
        (fistaConstantMomentum (gradientStep (diagQuad ![1, 100]) (1 / 100)) (9 / 11) x₀ k).1 ≤
      (9 / 10) ^ k * (diagQuad ![1, 100] x₀ + ‖x₀‖ ^ 2 / 2) := by
  have h := strongConvexOn_diagQuad_one_hundred.fistaConstantMomentum_gradientStep_rate
    lipschitzSmoothWith_diagQuad_one_hundred zero_le_one (η := 1 / 100) (by norm_num)
    (by norm_num) x₀ 0 k
  have hs : √(1 / 100 * 1 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 * 1 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs, diagQuad_zero] at h
  norm_num at h
  linarith

/-- On `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2`, gradient descent with step size `1 / K = 1 / 100` has the
rate factor `1 - 1 / κ = 99 / 100`. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    diagQuad ![1, 100] (gradientDescent (diagQuad ![1, 100]) (1 / 100) x₀ k) ≤
      (99 / 100) ^ k * diagQuad ![1, 100] x₀ := by
  have h := strongConvexOn_diagQuad_one_hundred.apply_gradientDescent_rate
    lipschitzSmoothWith_diagQuad_one_hundred
    (diagQuad_zero_le (fun i ↦ by fin_cases i <;> norm_num)) x₀ k
  rw [diagQuad_zero] at h
  norm_num at h
  linarith

/-- From the first axis vector, gradient descent with step size `1 / 100` on
`(x₀ ^ 2 + 100 * x₁ ^ 2) / 2` multiplies the only nonzero coordinate by `99 / 100` at each step,
so the objective after `k` steps is `(99 / 100) ^ (2 * k) / 2`. -/
theorem diagQuad_gradientDescent_one_hundred_single (k : ℕ) :
    diagQuad ![1, 100]
        (gradientDescent (diagQuad ![1, 100]) (1 / 100) (EuclideanSpace.single 0 1) k) =
      (99 / 100) ^ (2 * k) / 2 := by
  rw [gradientDescent_diagQuad, diagQuad_apply, Fin.sum_univ_two]
  norm_num
  ring

/-- From the first axis vector and from step `9` on, the objective along Nesterov's
constant-momentum scheme with momentum `9 / 11` is strictly smaller than along gradient descent
with the same step size `1 / 100`. -/
example {k : ℕ} (hk : 9 ≤ k) :
    diagQuad ![1, 100] (fistaConstantMomentum (gradientStep (diagQuad ![1, 100]) (1 / 100))
        (9 / 11) (EuclideanSpace.single 0 1) k).1 <
      diagQuad ![1, 100]
        (gradientDescent (diagQuad ![1, 100]) (1 / 100) (EuclideanSpace.single 0 1) k) := by
  have h := diagQuad_fistaConstantMomentum_one_hundred_le (EuclideanSpace.single 0 1) k
  have h1 : diagQuad ![(1 : ℝ), 100] (EuclideanSpace.single 0 1) = 1 / 2 := by
    simp [diagQuad_apply, Fin.sum_univ_two]
  rw [h1, PiLp.norm_single, norm_one] at h
  rw [diagQuad_gradientDescent_one_hundred_single]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hj : (9 / 10 : ℝ) ^ j ≤ ((99 / 100) ^ 2) ^ j :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h9 : 2 * (9 / 10 : ℝ) ^ 9 < ((99 / 100) ^ 2) ^ 9 := by norm_num
  have hpos : (0 : ℝ) < (9 / 10) ^ j := by positivity
  rw [pow_mul, pow_add]
  rw [pow_add] at h
  nlinarith

end TauCeti.Examples.FISTA

end
