/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Optimization.ConvexSmooth

/-!
# FISTA with constant momentum

FISTA with constant momentum accelerates a step map `T : E → E`, usually a proximal gradient
step, by extrapolation with a fixed coefficient `q`. Starting from `x₀` and `x_{-1} = x₀`, it sets
`x_{k+1} = T (x_k + q • (x_k - x_{k-1}))`. Here the method is iterated on the state
`(x_k, x_{k-1})` from `(x₀, x₀)`. With momentum `q = 0` the iterates are those of `T`.

For strongly convex problems the convergence proof uses the **strongly convex descent inequality**
of `T` at a step size `η > 0` and a modulus `μ ≥ 0` with `η * μ ≤ 1`:

`2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2`

for all `y` and all `x` in a set `S` containing the values of `T`. For a `μ`-strongly convex,
`K`-smooth `f` and `η * K ≤ 1`, the gradient step `T = gradientStep f η` satisfies it with `F = f`
and `S = Set.univ` (`StrongConvexOn.mul_apply_gradientStep_sub_le`), and the method is then
Nesterov's constant-momentum scheme. For a proximal gradient step with `F = f + g` and `S` the
effective domain of `g` it is the strongly convex form of the fundamental inequality of
Beck (2017, Theorem 10.16).

Write `s = √(η * μ)` and take the momentum `q = (1 - s) / (1 + s)`. Applying the descent
inequality at the extrapolated point against `x_k` and against a comparison point `z ∈ S`, with
weights `1 - s` and `s`, shows that the quantity

`L_k = 2 * η * (F x_k - F z) + ‖x_k - (1 - s) • x_{k-1} - s • z‖ ^ 2`

satisfies `L_{k+1} ≤ (1 - s) * L_k` at each step, provided `x₀ ∈ S`. This gives the bound

`F x_k - F z ≤ (1 - s) ^ k * (F x₀ - F z + μ / 2 * ‖x₀ - z‖ ^ 2)`.

The comparison point need not be a minimizer; taking a minimizer `z = x⋆` gives a bound on the
suboptimality, which is an accelerated linear rate when `0 < η` and `0 < μ`, so that `s > 0`.
For `μ = 0` the factor `1 - s` is one and the bound gives no linear convergence. For `0 < μ ≤ K`,
`η = 1 / K` and the condition number `κ = K / μ`, the factor is `s = 1 / √κ`, the momentum is
`q = (√κ - 1) / (√κ + 1)` and the rate is `(1 - 1 / √κ) ^ k`, against `(1 - 1 / κ) ^ k` for
gradient descent (`StrongConvexOn.apply_gradientDescent_rate`).

The Lyapunov function and the structure of the proof are adapted from those of FISTA
(`TauCeti.fista_lyapunov_le` and `TauCeti.fista_rate_of_descent`): for `s > 0` and `t = 1 / s`,
the norm term of `L_k` is `s ^ 2 * ‖t • x_k - (t - 1) • x_{k-1} - z‖ ^ 2`, the norm term of the
FISTA Lyapunov function with a constant `t` in place of the FISTA momentum `t_k`.

## Main definitions

* `TauCeti.fistaConstantMomentumStep`: one step of FISTA with constant momentum on the state
  `(x_k, x_{k-1})`.
* `TauCeti.fistaConstantMomentum`: the `k`-th state of FISTA with constant momentum from `x₀`.

## Main statements

* `TauCeti.fistaConstantMomentum_lyapunov_le`: the Lyapunov function of FISTA with constant
  momentum after `k` steps is at most `(1 - s) ^ k` times its initial value.
* `TauCeti.fistaConstantMomentum_rate_of_descent`: the accelerated linear rate for a step map with
  the strongly convex descent inequality.
* `StrongConvexOn.fistaConstantMomentum_gradientStep_rate`: the accelerated linear rate of
  Nesterov's constant-momentum scheme on a strongly convex `K`-smooth function with `η * K ≤ 1`.

## References

* A. Beck, *First-order methods in optimization*, SIAM, 2017, Theorems 10.16 and 10.42.
* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.2.3 with
  the constant step scheme (2.2.22).
-/

public section

open scoped NNReal RealInnerProductSpace

namespace TauCeti

/-! ### The iteration -/

section Iteration

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One step of FISTA with constant momentum `q` for the step map `T` on the state
`(x_k, x_{k-1})`: the new state is `(T (x_k + q • (x_k - x_{k-1})), x_k)`. -/
def fistaConstantMomentumStep (T : E → E) (q : ℝ) (s : E × E) : E × E :=
  (T (s.1 + q • (s.1 - s.2)), s.1)

/-- The `k`-th state `(x_k, x_{k-1})` of FISTA with constant momentum `q` for the step map `T`,
started from `(x₀, x₀)`. -/
def fistaConstantMomentum (T : E → E) (q : ℝ) (x₀ : E) (k : ℕ) : E × E :=
  (fistaConstantMomentumStep T q)^[k] (x₀, x₀)

theorem fistaConstantMomentum_def (T : E → E) (q : ℝ) (x₀ : E) (k : ℕ) :
    fistaConstantMomentum T q x₀ k = (fistaConstantMomentumStep T q)^[k] (x₀, x₀) :=
  (rfl)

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

/-- The first step of FISTA with constant momentum is a plain step of `T`. -/
@[simp]
theorem fistaConstantMomentum_one (T : E → E) (q : ℝ) (x₀ : E) :
    fistaConstantMomentum T q x₀ 1 = (T x₀, x₀) := by
  rw [fistaConstantMomentum_succ, fistaConstantMomentumStep_def]
  simp

/-- With momentum `0`, FISTA with constant momentum is the plain iteration of `T`. -/
@[simp]
theorem fistaConstantMomentum_zero_momentum_fst (T : E → E) (x₀ : E) (k : ℕ) :
    (fistaConstantMomentum T 0 x₀ k).1 = T^[k] x₀ := by
  have h : Function.Semiconj Prod.fst (fistaConstantMomentumStep T 0) T := fun s ↦ by
    simp [fistaConstantMomentumStep_def]
  rw [fistaConstantMomentum_def]
  exact h.iterate_right k (x₀, x₀)

end Iteration

/-! ### The rate -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The identity behind the Lyapunov function of FISTA with constant momentum, in the
displacements `d = x_k - x_{k-1}`, `e = x_k - z` and `r = x_{k+1} - x_k`. When
`q * (1 + s) = 1 - s`, the descent inequalities against `x_k` and `z`, weighted by `1 - s` and
`s`, add up to the change of the Lyapunov function, up to the term in `‖d‖ ^ 2`. -/
private theorem norm_sq_add_norm_sq_add_mul_norm_sq (d e r : E) {s q : ℝ}
    (hq : q * (1 + s) = 1 - s) :
    (1 - s) * ((1 - s ^ 2) * ‖q • d‖ ^ 2 - ‖r‖ ^ 2) +
        s * ((1 - s ^ 2) * ‖e + q • d‖ ^ 2 - ‖r + e‖ ^ 2) +
        (1 - s) ^ 2 * (1 - s - q) * ‖d‖ ^ 2 =
      (1 - s) * ‖(1 - s) • d + s • e‖ ^ 2 - ‖r + s • e‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, real_inner_comm d e, real_inner_comm e r,
    RCLike.conj_to_real]
  linear_combination (2 * s * (1 - s) * ⟪d, e⟫ + q * (1 - s) * ⟪d, d⟫) * hq

variable {F : E → ℝ} {T : E → E} {S : Set E} {η μ : ℝ}

/-- One step of the Lyapunov function of FISTA with constant momentum: its value at `k + 1` is at
most `1 - √(η * μ)` times its value at `k`. -/
private theorem fistaConstantMomentum_lyapunov_succ_le (hημ₀ : 0 ≤ η * μ) (hημ : η * μ ≤ 1)
    (hT : ∀ y, ∀ x ∈ S, 2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2)
    (hTS : ∀ y, T y ∈ S) {x₀ z : E} (hx₀ : x₀ ∈ S) (hz : z ∈ S) (k : ℕ) :
    2 * η * (F (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ (k + 1)).1 - F z) +
        ‖(fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ (k + 1)).1 -
          (1 - √(η * μ)) • (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀
            (k + 1)).2 - √(η * μ) • z‖ ^ 2 ≤
      (1 - √(η * μ)) *
        (2 * η * (F (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 - F z) +
          ‖(fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 -
            (1 - √(η * μ)) • (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀
              k).2 - √(η * μ) • z‖ ^ 2) := by
  set s := √(η * μ)
  set q := (1 - s) / (1 + s)
  have hs2 : s ^ 2 = η * μ := Real.sq_sqrt hημ₀
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 (Real.sqrt_le_one.2 hημ)
  have hq : q * (1 + s) = 1 - s := div_mul_cancel₀ _ (by positivity)
  have hqs : 0 ≤ 1 - s - q := sub_nonneg.2 (div_le_self hs1 (le_add_of_nonneg_right hs0))
  set a := (fistaConstantMomentum T q x₀ k).1
  set b := (fistaConstantMomentum T q x₀ k).2
  set y := a + q • (a - b)
  have haS : a ∈ S := by
    rcases k with _ | k
    · simpa only [a, fistaConstantMomentum_zero] using hx₀
    · simpa only [a, fistaConstantMomentum_succ_fst] using hTS _
  rw [fistaConstantMomentum_succ_snd, fistaConstantMomentum_succ_fst]
  have hA := hT y a haS
  have hB := hT y z hz
  rw [← hs2] at hA hB
  have hid := norm_sq_add_norm_sq_add_mul_norm_sq (a - b) (a - z) (T y - a) hq
  have h₁ : y - a = q • (a - b) := add_sub_cancel_left a _
  have h₂ : y - z = a - z + q • (a - b) := by simp only [y]; abel
  have h₃ : T y - z = T y - a + (a - z) := (sub_add_sub_cancel _ _ _).symm
  have h₄ : a - (1 - s) • b - s • z = (1 - s) • (a - b) + s • (a - z) := by module
  have h₅ : T y - (1 - s) • a - s • z = T y - a + s • (a - z) := by module
  rw [h₁] at hA
  rw [h₂, h₃] at hB
  rw [h₄, h₅]
  have hslack : 0 ≤ (1 - s) ^ 2 * (1 - s - q) * ‖a - b‖ ^ 2 := by positivity
  linear_combination (1 - s) * hA + s * hB + hid + hslack

/-- **The Lyapunov function of FISTA with constant momentum.** Let `0 ≤ η * μ ≤ 1`, write
`s = √(η * μ)`, and let `T` satisfy the strongly convex descent inequality
`2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2` for all `y` and all `x ∈ S`,
where `S` contains the values of `T`, the starting point `x₀` and the comparison point `z`. Then
along FISTA with momentum `(1 - s) / (1 + s)`, for every `k`,
`2 * η * (F x_k - F z) + ‖x_k - (1 - s) • x_{k-1} - s • z‖ ^ 2` is at most
`(1 - s) ^ k * (2 * η * (F x₀ - F z) + η * μ * ‖x₀ - z‖ ^ 2)`. -/
theorem fistaConstantMomentum_lyapunov_le (hημ₀ : 0 ≤ η * μ) (hημ : η * μ ≤ 1)
    (hT : ∀ y, ∀ x ∈ S, 2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2)
    (hTS : ∀ y, T y ∈ S) {x₀ z : E} (hx₀ : x₀ ∈ S) (hz : z ∈ S) (k : ℕ) :
    2 * η * (F (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 - F z) +
        ‖(fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 -
          (1 - √(η * μ)) • (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).2 -
            √(η * μ) • z‖ ^ 2 ≤
      (1 - √(η * μ)) ^ k * (2 * η * (F x₀ - F z) + η * μ * ‖x₀ - z‖ ^ 2) := by
  have hs1 : 0 ≤ 1 - √(η * μ) := sub_nonneg.2 (Real.sqrt_le_one.2 hημ)
  have h : x₀ - (1 - √(η * μ)) • x₀ - √(η * μ) • z = √(η * μ) • (x₀ - z) := by module
  refine (le_geom (u := fun j ↦
      2 * η * (F (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ j).1 - F z) +
        ‖(fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ j).1 -
          (1 - √(η * μ)) • (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ j).2 -
            √(η * μ) • z‖ ^ 2) hs1 k
    fun j _ ↦ fistaConstantMomentum_lyapunov_succ_le hημ₀ hημ hT hTS hx₀ hz j).trans_eq ?_
  simp [h, norm_smul, mul_pow, Real.sq_sqrt hημ₀]

/-- **The accelerated linear rate of FISTA with constant momentum.** Let `0 < η`, `0 ≤ μ` and
`η * μ ≤ 1`, write `s = √(η * μ)`, and let `T` satisfy the strongly convex descent inequality
`2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2` for all `y` and all `x ∈ S`,
where `S` contains the values of `T`, the starting point `x₀` and the comparison point `z`. Then
the `k`-th iterate of FISTA with momentum `(1 - s) / (1 + s)` satisfies
`F x_k - F z ≤ (1 - s) ^ k * (F x₀ - F z + μ / 2 * ‖x₀ - z‖ ^ 2)`. -/
theorem fistaConstantMomentum_rate_of_descent (hη : 0 < η) (hμ : 0 ≤ μ) (hημ : η * μ ≤ 1)
    (hT : ∀ y, ∀ x ∈ S, 2 * η * (F (T y) - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2)
    (hTS : ∀ y, T y ∈ S) {x₀ z : E} (hx₀ : x₀ ∈ S) (hz : z ∈ S) (k : ℕ) :
    F (fistaConstantMomentum T ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 - F z ≤
      (1 - √(η * μ)) ^ k * (F x₀ - F z + μ / 2 * ‖x₀ - z‖ ^ 2) := by
  have hL := fistaConstantMomentum_lyapunov_le (by positivity) hημ hT hTS hx₀ hz k
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * η)
  linear_combination hL + sq_nonneg ‖(fistaConstantMomentum T ((1 - √(η * μ)) /
    (1 + √(η * μ))) x₀ k).1 - (1 - √(η * μ)) • (fistaConstantMomentum T ((1 - √(η * μ)) /
      (1 + √(η * μ))) x₀ k).2 - √(η * μ) • z‖

/-- **The accelerated linear rate of Nesterov's constant-momentum scheme.** Let `f` be
`μ`-strongly convex and `K`-smooth with `0 ≤ μ`, and `0 < η` with `η * K ≤ 1`; write
`s = √(η * μ)`. Then for every `k` the `k`-th iterate of FISTA with the gradient step
`gradientStep f η` and momentum `(1 - s) / (1 + s)` satisfies
`f x_k - f u ≤ (1 - s) ^ k * (f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2)` for every `u`; taking `u` the
minimizer bounds the suboptimality. For `μ = 0` the factor `1 - s` is one. For `0 < μ`,
`η = 1 / K` and `κ = K / μ`, the factor `1 - s` is `1 - 1 / √κ` and the momentum is
`(√κ - 1) / (√κ + 1)`. -/
theorem _root_.StrongConvexOn.fistaConstantMomentum_gradientStep_rate [CompleteSpace E]
    {K : ℝ≥0} {f : E → ℝ}
    (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f) (hμ : 0 ≤ μ)
    (hη : 0 < η) (hηK : η * K ≤ 1) (x₀ u : E) (k : ℕ) :
    f (fistaConstantMomentum (gradientStep f η) ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 -
        f u ≤
      (1 - √(η * μ)) ^ k * (f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim _ (0 : E)]
  have hμK : μ ≤ K := hs.le_of_lipschitzSmoothWith hf Set.nontrivial_univ
  exact fistaConstantMomentum_rate_of_descent hη hμ
    ((mul_le_mul_of_nonneg_left hμK hη.le).trans hηK)
    (fun _ _ _ ↦ hs.mul_apply_gradientStep_sub_le hf hη.le hηK (Set.mem_univ _) (Set.mem_univ _))
    (fun _ ↦ Set.mem_univ _) (Set.mem_univ x₀) (Set.mem_univ u) k

end TauCeti

end
