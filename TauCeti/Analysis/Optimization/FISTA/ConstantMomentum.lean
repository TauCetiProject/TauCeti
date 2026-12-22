/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.Optimization.ConvexSmooth
import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex

/-!
# FISTA with constant momentum

For strongly convex objectives, the momentum of FISTA (`TauCeti.fista`) can be frozen at a
constant `q`. Starting from `x₀` with `x_{-1} = x₀`, the method sets
`y_k = x_k + q • (x_k - x_{k-1})` and `x_{k+1} = T y_k` for a step map `T : E → E`, usually a
proximal gradient step. It is iterated here on the state `(x_k, x_{k-1})` from `(x₀, x₀)`.

The only properties of `T` and of the objective `F : E → ℝ` the convergence proof uses are, for
`0 ≤ μ` and `0 < η` with `η * μ ≤ 1`:

* `F` is `μ`-strongly convex on a set `S` containing the values of `T`;
* the **strongly convex descent inequality** at step size `η`: for all `y` and all `x ∈ S`,
  `2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2`.

For a `μ`-strongly convex, `K`-smooth `f` and `η * K ≤ 1`, the gradient step
`T = gradientStep f η` has both properties with `F = f` and `S = Set.univ`
(`StrongConvexOn.mul_apply_gradientStep_sub_le`), and the method is then Nesterov's
constant-momentum scheme. For a proximal gradient step this is the fundamental inequality of
Beck (2017, Theorem 10.16) with strong convexity, with `F = f + g` and `S` the effective domain
of `g`.

Let `θ = √(η * μ)` and take the momentum `q = (1 - θ) / (1 + θ)`. For a comparison point `z ∈ S`
and a start `x₀ ∈ S`, the quantity

`2 * η * (F x_k - F z) + ‖x_k - (1 - θ) • x_{k-1} - θ • z‖ ^ 2`

decreases by the factor `1 - θ` at each step. This gives the accelerated linear rate

`F x_k - F z ≤ (1 - θ) ^ k * (F x₀ - F z + μ / 2 * ‖x₀ - z‖ ^ 2)`.

With `0 < μ`, `η = 1 / K` and the condition number `κ = K / μ`, the momentum is
`(√κ - 1) / (√κ + 1)` and the factor is `1 - 1 / √κ`, against `1 - 1 / κ` for gradient descent
(`StrongConvexOn.apply_gradientDescent_rate`). For `μ = 0` the momentum is `1` and the bound only
says `F x_k - F z ≤ F x₀ - F z`.

## Main definitions

* `TauCeti.fistaConstantMomentumStep`: one step on the state `(x_k, x_{k-1})`.
* `TauCeti.fistaConstantMomentum`: the `k`-th state from `x₀`.

## Main statements

* `TauCeti.fistaConstantMomentum_lyapunov_le`: the Lyapunov function decreases geometrically.
* `TauCeti.fistaConstantMomentum_rate_of_descent`: the accelerated linear rate for a step map
  with the strongly convex descent inequality.
* `TauCeti.fistaConstantMomentum_gradientStep_strongConvex_rate`: the accelerated linear rate of
  Nesterov's constant-momentum scheme on a strongly convex smooth function.

## References

* A. Beck, *First-order methods in optimization*, SIAM, 2017, Theorems 10.16 and 10.42.
* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.2.3 with
  scheme (2.2.22).
-/

public section

open scoped NNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The iteration -/

/-- One step of FISTA with constant momentum `q` for the step map `T`, on the state
`(x_k, x_{k-1})`: the new state is `(T (x_k + q • (x_k - x_{k-1})), x_k)`. -/
def fistaConstantMomentumStep (T : E → E) (q : ℝ) (s : E × E) : E × E :=
  (T (s.1 + q • (s.1 - s.2)), s.1)

/-- The `k`-th state `(x_k, x_{k-1})` of FISTA with constant momentum `q` for the step map `T`,
started from `(x₀, x₀)`. -/
def fistaConstantMomentum (T : E → E) (q : ℝ) (x₀ : E) (k : ℕ) : E × E :=
  (fistaConstantMomentumStep T q)^[k] (x₀, x₀)

theorem fistaConstantMomentumStep_def (T : E → E) (q : ℝ) (s : E × E) :
    fistaConstantMomentumStep T q s = (T (s.1 + q • (s.1 - s.2)), s.1) :=
  (rfl)

@[simp]
theorem fistaConstantMomentum_zero (T : E → E) (q : ℝ) (x₀ : E) :
    fistaConstantMomentum T q x₀ 0 = (x₀, x₀) :=
  (rfl)

theorem fistaConstantMomentum_succ (T : E → E) (q : ℝ) (x₀ : E) (k : ℕ) :
    fistaConstantMomentum T q x₀ (k + 1) =
      fistaConstantMomentumStep T q (fistaConstantMomentum T q x₀ k) := by
  rw [fistaConstantMomentum, fistaConstantMomentum, Function.iterate_succ_apply']

/-- The iterate `x_{k+1}` is the step map applied to the extrapolated point
`x_k + q • (x_k - x_{k-1})`. -/
theorem fistaConstantMomentum_succ_fst (T : E → E) (q : ℝ) (x₀ : E) (k : ℕ) :
    (fistaConstantMomentum T q x₀ (k + 1)).1 =
      T ((fistaConstantMomentum T q x₀ k).1 +
        q • ((fistaConstantMomentum T q x₀ k).1 - (fistaConstantMomentum T q x₀ k).2)) := by
  rw [fistaConstantMomentum_succ, fistaConstantMomentumStep_def]

/-- The second component of the state after `k + 1` steps is the iterate `x_k`. -/
@[simp]
theorem fistaConstantMomentum_succ_snd (T : E → E) (q : ℝ) (x₀ : E) (k : ℕ) :
    (fistaConstantMomentum T q x₀ (k + 1)).2 = (fistaConstantMomentum T q x₀ k).1 := by
  rw [fistaConstantMomentum_succ, fistaConstantMomentumStep_def]

/-- With momentum `0` the method is the plain iteration of the step map. -/
theorem fistaConstantMomentum_zero_momentum_fst (T : E → E) (x₀ : E) (k : ℕ) :
    (fistaConstantMomentum T 0 x₀ k).1 = T^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fistaConstantMomentum_succ_fst, zero_smul, add_zero, ih,
      Function.iterate_succ_apply']

/-! ### The rate -/

/-- `(1 + θ) * ‖y - z'‖ ^ 2 ≤ θ ^ 3 * ‖a - z‖ ^ 2 + ‖a - (1 - θ) • b - θ • z‖ ^ 2` for the
extrapolated point `y = a + ((1 - θ) / (1 + θ)) • (a - b)` and the convex combination
`z' = θ • z + (1 - θ) • a`: the displacement `y - z'` is the convex combination of `θ • (a - z)`
and `a - (1 - θ) • b - θ • z` with weights `θ / (1 + θ)` and `1 / (1 + θ)`. -/
private theorem one_add_mul_norm_extrapolate_sub_sq_le {θ : ℝ} (hθ : 0 ≤ θ) (a b z : E) :
    (1 + θ) * ‖a + ((1 - θ) / (1 + θ)) • (a - b) - (θ • z + (1 - θ) • a)‖ ^ 2 ≤
      θ ^ 3 * ‖a - z‖ ^ 2 + ‖a - (1 - θ) • b - θ • z‖ ^ 2 := by
  have hpos : 0 < 1 + θ := by positivity
  have hw : a + ((1 - θ) / (1 + θ)) • (a - b) - (θ • z + (1 - θ) • a) =
      (θ / (1 + θ)) • (θ • (a - z)) + (1 / (1 + θ)) • (a - (1 - θ) • b - θ • z) := by
    refine smul_right_injective E hpos.ne' ?_
    dsimp only
    match_scalars <;> field_simp <;> ring
  rw [hw, norm_smul_add_smul_sq_of_add_eq_one (by field_simp; ring), norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  have h := mul_nonneg hθ (sq_nonneg ‖θ • (a - z) - (a - (1 - θ) • b - θ • z)‖)
  field_simp
  nlinarith

variable {F : E → ℝ} {T : E → E} {S : Set E} {μ η : ℝ}

/-- One step of the Lyapunov function of FISTA with constant momentum: it decreases by the factor
`1 - θ`, where `θ = √(η * μ)`. -/
private theorem fistaConstantMomentum_lyapunov_succ_le (hμ : 0 ≤ μ) (hη : 0 ≤ η)
    (hημ : η * μ ≤ 1) (hF : StrongConvexOn S μ F)
    (hT : ∀ y, ∀ x ∈ S, 2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2)
    {a b z : E} (ha : a ∈ S) (hz : z ∈ S) :
    2 * η * (F (T (a + ((1 - √(η * μ)) / (1 + √(η * μ))) • (a - b))) - F z) +
        ‖T (a + ((1 - √(η * μ)) / (1 + √(η * μ))) • (a - b)) - (1 - √(η * μ)) • a -
          √(η * μ) • z‖ ^ 2 ≤
      (1 - √(η * μ)) * (2 * η * (F a - F z) + ‖a - (1 - √(η * μ)) • b - √(η * μ) • z‖ ^ 2) := by
  set θ := √(η * μ)
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  have hθsq : θ ^ 2 = η * μ := Real.sq_sqrt (by positivity)
  have hθ1 : θ ≤ 1 := Real.sqrt_le_one.mpr hημ
  set y := a + ((1 - θ) / (1 + θ)) • (a - b)
  set z' := θ • z + (1 - θ) • a
  have hz' : z' ∈ S := hF.1 hz ha hθ0 (sub_nonneg.2 hθ1) (add_sub_cancel θ 1)
  -- The descent inequality at the convex combination `z'` of the comparison point and `a`.
  have hdesc := hT y z' hz'
  have hdist : T y - z' = T y - (1 - θ) • a - θ • z := by
    simp only [z']
    module
  rw [hdist] at hdesc
  -- Strong convexity of `F` between `z` and `a`.
  have hconv := hF.2 hz ha hθ0 (sub_nonneg.2 hθ1) (add_sub_cancel θ 1)
  simp only [smul_eq_mul, norm_sub_rev z a] at hconv
  -- The extrapolation step, weighted by `1 - θ ≥ 0`.
  have hnorm : (1 - θ) * ((1 + θ) * ‖y - z'‖ ^ 2) ≤
      (1 - θ) * (θ ^ 3 * ‖a - z‖ ^ 2 + ‖a - (1 - θ) • b - θ • z‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (one_add_mul_norm_extrapolate_sub_sq_le hθ0 a b z)
      (sub_nonneg.2 hθ1)
  have hconv' := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ 2 * η)
  rw [← hθsq] at hdesc
  linear_combination hdesc + hconv' + hnorm + θ * (1 - θ) * ‖a - z‖ ^ 2 * hθsq

/-- **The Lyapunov function of FISTA with constant momentum.** Let `0 ≤ μ` and `0 ≤ η` with
`η * μ ≤ 1`, and write `θ = √(η * μ)`. Let `F` be `μ`-strongly convex on a set `S` containing the
values of `T`, the start `x₀` and the comparison point `z`, and let `T` satisfy the strongly convex
descent inequality `2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2` for all
`y` and all `x ∈ S`. Then along FISTA with momentum `(1 - θ) / (1 + θ)`, for every `k`,
`2 * η * (F x_k - F z) + ‖x_k - (1 - θ) • x_{k-1} - θ • z‖ ^ 2` is at most `(1 - θ) ^ k` times
its initial value `2 * η * (F x₀ - F z) + η * μ * ‖x₀ - z‖ ^ 2`. -/
theorem fistaConstantMomentum_lyapunov_le (hμ : 0 ≤ μ) (hη : 0 ≤ η) (hημ : η * μ ≤ 1)
    (hF : StrongConvexOn S μ F)
    (hT : ∀ y, ∀ x ∈ S, 2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2)
    (hTS : ∀ y, T y ∈ S) {x₀ z : E} (hx₀ : x₀ ∈ S) (hz : z ∈ S) (k : ℕ) :
    2 * η * (F (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 - F z) +
        ‖(fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 -
          (1 - √(η * μ)) • (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).2 -
          √(η * μ) • z‖ ^ 2 ≤
      (1 - √(η * μ)) ^ k * (2 * η * (F x₀ - F z) + η * μ * ‖x₀ - z‖ ^ 2) := by
  have hmem (j : ℕ) :
      (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ j).1 ∈ S := by
    rcases j with _ | j
    · exact hx₀
    · rw [fistaConstantMomentum_succ_fst]
      exact hTS _
  induction k with
  | zero =>
    have h : x₀ - (1 - √(η * μ)) • x₀ - √(η * μ) • z = √(η * μ) • (x₀ - z) := by module
    rw [fistaConstantMomentum_zero, pow_zero, one_mul, h, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (by positivity)]
  | succ k ih =>
    rw [fistaConstantMomentum_succ_fst, fistaConstantMomentum_succ_snd]
    refine (fistaConstantMomentum_lyapunov_succ_le hμ hη hημ hF hT (hmem k) hz).trans ?_
    refine (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (Real.sqrt_le_one.mpr hημ))).trans_eq ?_
    ring

/-- **The accelerated linear rate of FISTA with constant momentum.** Let `0 ≤ μ` and `0 < η`
with `η * μ ≤ 1`, and write `θ = √(η * μ)`. Let `F` be `μ`-strongly convex on a set `S`
containing the values of `T`, the start `x₀` and the comparison point `z`, and let `T` satisfy the
strongly convex descent inequality
`2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2` for all `y` and all `x ∈ S`.
Then FISTA with momentum `(1 - θ) / (1 + θ)` satisfies, for every `k`,
`F x_k - F z ≤ (1 - θ) ^ k * (F x₀ - F z + μ / 2 * ‖x₀ - z‖ ^ 2)`. -/
theorem fistaConstantMomentum_rate_of_descent (hμ : 0 ≤ μ) (hη : 0 < η) (hημ : η * μ ≤ 1)
    (hF : StrongConvexOn S μ F)
    (hT : ∀ y, ∀ x ∈ S, 2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2)
    (hTS : ∀ y, T y ∈ S) {x₀ z : E} (hx₀ : x₀ ∈ S) (hz : z ∈ S) (k : ℕ) :
    F (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 - F z ≤
      (1 - √(η * μ)) ^ k * (F x₀ - F z + μ / 2 * ‖x₀ - z‖ ^ 2) := by
  have hL := fistaConstantMomentum_lyapunov_le hμ hη.le hημ hF hT hTS hx₀ hz k
  set x := fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k
  have hsq := sq_nonneg ‖x.1 - (1 - √(η * μ)) • x.2 - √(η * μ) • z‖
  have h2η : 0 < 2 * η := by positivity
  have hfac : (1 - √(η * μ)) ^ k * (2 * η * (F x₀ - F z) + η * μ * ‖x₀ - z‖ ^ 2) =
      2 * η * ((1 - √(η * μ)) ^ k * (F x₀ - F z + μ / 2 * ‖x₀ - z‖ ^ 2)) := by
    ring
  rw [hfac] at hL
  exact le_of_mul_le_mul_left (by linarith) h2η

/-- **The accelerated linear rate of Nesterov's constant-momentum scheme.** Let `f` be
`μ`-strongly convex and `K`-smooth with `0 ≤ μ`, and `0 < η` with `η * K ≤ 1`; write
`θ = √(η * μ)`. Then FISTA with the gradient step `gradientStep f η` and momentum
`(1 - θ) / (1 + θ)` satisfies, for every comparison point `u` and every `k`,
`f x_k - f u ≤ (1 - θ) ^ k * (f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2)`. For `0 < μ`, `η = 1 / K` and
`κ = K / μ` the momentum is `(√κ - 1) / (√κ + 1)` and the factor is `1 - 1 / √κ`; taking `u` a
minimizer bounds the suboptimality. -/
theorem fistaConstantMomentum_gradientStep_strongConvex_rate [CompleteSpace E] {K : ℝ≥0}
    {f : E → ℝ} (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f) (hμ : 0 ≤ μ)
    (hη : 0 < η) (hηK : η * K ≤ 1) (x₀ u : E) (k : ℕ) :
    f (fistaConstantMomentum (gradientStep f η) ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 -
        f u ≤
      (1 - √(η * μ)) ^ k * (f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim (fistaConstantMomentum _ _ x₀ k).1 u, Subsingleton.elim x₀ u]
    simp
  -- On a nontrivial space the strong convexity modulus is at most the smoothness constant.
  have hμK : μ ≤ K := hs.le_of_lipschitzSmoothWith hf Set.nontrivial_univ
  have hημ : η * μ ≤ 1 := (mul_le_mul_of_nonneg_left hμK hη.le).trans hηK
  exact fistaConstantMomentum_rate_of_descent hμ hη hημ hs
    (fun _ _ _ ↦ hs.mul_apply_gradientStep_sub_le hf hη.le hηK (Set.mem_univ _) (Set.mem_univ _))
    (fun _ ↦ Set.mem_univ _) (Set.mem_univ x₀) (Set.mem_univ u) k

end TauCeti

end
