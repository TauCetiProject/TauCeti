/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Optimization.SubgradientMethod
public import Mathlib.Basic.Real.Sign
import TauCeti.Analysis.PSeries.Shifted

/-!
# Examples of the subgradient method

On `ℝ`, the sign (with `Real.sign 0 = 0`) is a subgradient of the absolute value of norm at most
`1`, and the subgradient method on the absolute value with sign subgradients
(`TauCeti.Examples.SubgradientMethod.absSubgradientMethod`) checks the rates of
`TauCeti.subgradientMethod_rate`:

* with unit steps from `1`, the first step reaches the minimizer `0`, and the bound of
  `TauCeti.subgradientMethod_rate` at `k = 0` is `(1 + 1) / 2 = 1`, the gap at the start, so it is
  attained;
* with steps `2` from `1 / 2`, the first step overshoots to `-3 / 2`, whose value `3 / 2` exceeds
  the value `1 / 2` at the start: the subgradient method is not a descent method, and its bounds
  control the best of the iterates;
* when `η i ≥ 0`, `∑ η i = ∞` and `∑ η i ^ 2 < ∞`, the bound of `TauCeti.subgradientMethod_rate`
  tends to `0`. The steps `1 / (i + 1)` satisfy these conditions, and with them the best value of
  the method on the absolute value tends to `0` from every start.

All declarations are in the namespace `TauCeti.Examples.SubgradientMethod`.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Section 3.2.3.
-/

public section

open Filter Finset
open scoped RealInnerProductSpace Topology

namespace TauCeti.Examples.SubgradientMethod

/-- The subgradient inequality of the absolute value at the sign. -/
theorem abs_add_inner_sign_le (x u : ℝ) : |x| + ⟪Real.sign x, u - x⟫ ≤ |u| := by
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]
    linarith [neg_le_abs u]
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]
    linarith [le_abs_self u]

/-- The sign is a subgradient of the absolute value. -/
theorem sign_mem_subdifferential_abs (x : ℝ) :
    Real.sign x ∈ subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) x :=
  (mem_subdifferential_coe_iff _ _).2 fun u ↦ by
    simpa only [innerₗ_apply_apply, real_inner_comm] using abs_add_inner_sign_le x u

/-- The sign has norm at most `1`. -/
theorem norm_sign_le_one (x : ℝ) : ‖Real.sign x‖ ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-- The subgradient method on the absolute value with sign subgradients, steps `η` and start
`x₀`: `x (i + 1) = x i - η i • Real.sign (x i)`. -/
noncomputable def absSubgradientMethod (η : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | i + 1 => absSubgradientMethod η x₀ i - η i • Real.sign (absSubgradientMethod η x₀ i)

/-- The subgradient method on the absolute value starts at `x₀`. -/
@[simp]
theorem absSubgradientMethod_zero (η : ℕ → ℝ) (x₀ : ℝ) : absSubgradientMethod η x₀ 0 = x₀ :=
  (rfl)

/-- One step of the subgradient method on the absolute value. -/
theorem absSubgradientMethod_succ (η : ℕ → ℝ) (x₀ : ℝ) (i : ℕ) :
    absSubgradientMethod η x₀ (i + 1) =
      absSubgradientMethod η x₀ i - η i • Real.sign (absSubgradientMethod η x₀ i) :=
  (rfl)

/-! ### Unit steps from `1` -/

/-- With unit steps from `1`, the first step reaches the minimizer `0`. -/
theorem absSubgradientMethod_one_one_one : absSubgradientMethod (fun _ ↦ 1) 1 1 = 0 := by
  simp [absSubgradientMethod_succ, Real.sign_one]

/-- With unit steps from `1`, `G = 1` and comparator `0`, `TauCeti.subgradientMethod_rate`
applies, and its bound at `k = 0` is `(1 + 1) / 2 = 1`. -/
example : ∃ i ≤ 0, |absSubgradientMethod (fun _ ↦ 1) 1 i| - |(0 : ℝ)| ≤
    (‖(1 : ℝ) - 0‖ ^ 2 + 1 ^ 2 * ∑ _j ∈ range 1, (1 : ℝ) ^ 2) / (2 * ∑ _j ∈ range 1, (1 : ℝ)) :=
  subgradientMethod_rate (f := fun z : ℝ ↦ |z|)
    (g := fun i ↦ Real.sign (absSubgradientMethod (fun _ ↦ 1) 1 i))
    (fun i _ ↦ absSubgradientMethod_succ _ _ i) (fun _ _ ↦ one_pos)
    (fun _ _ ↦ abs_add_inner_sign_le _ 0) fun _ _ ↦ norm_sign_le_one _

/-- The bound at `k = 0` with unit steps from `1` is attained: it equals the gap `|1| - |0|` at
the start. -/
example : (‖(1 : ℝ) - 0‖ ^ 2 + 1 ^ 2 * ∑ _j ∈ range 1, (1 : ℝ) ^ 2) /
    (2 * ∑ _j ∈ range 1, (1 : ℝ)) = |absSubgradientMethod (fun _ ↦ 1) 1 0| - |(0 : ℝ)| := by
  norm_num

/-! ### Steps `2` from `1 / 2` -/

/-- With steps `2` from `1 / 2`, the first step overshoots to `-3 / 2`. -/
theorem absSubgradientMethod_two_half_one :
    absSubgradientMethod (fun _ ↦ 2) (1 / 2) 1 = -3 / 2 := by
  rw [absSubgradientMethod_succ, absSubgradientMethod_zero, Real.sign_of_pos (by norm_num)]
  norm_num

/-- With steps `2` from `1 / 2`, the value increases at the first step: the subgradient method is
not a descent method. -/
example : |absSubgradientMethod (fun _ ↦ 2) (1 / 2) 0| <
    |absSubgradientMethod (fun _ ↦ 2) (1 / 2) 1| := by
  rw [absSubgradientMethod_two_half_one, absSubgradientMethod_zero]
  norm_num [abs_of_pos, abs_of_neg]

/-! ### Robbins–Monro steps -/

/-- When `η i ≥ 0`, `∑ η i = ∞` and `∑ η i ^ 2 < ∞`, the bound
`(c + G ^ 2 * ∑_{j ≤ k} η j ^ 2) / (2 * ∑_{j ≤ k} η j)` of `TauCeti.subgradientMethod_rate`, with
`c = ‖x 0 - u‖ ^ 2`, tends to `0`. -/
theorem tendsto_subgradientMethod_rate_bound {η : ℕ → ℝ} (hη : ∀ i, 0 ≤ η i)
    (hdiv : ¬Summable η) (hsq : Summable fun i ↦ η i ^ 2) (c G : ℝ) :
    Tendsto (fun k ↦ (c + G ^ 2 * ∑ j ∈ range (k + 1), η j ^ 2) /
      (2 * ∑ j ∈ range (k + 1), η j)) atTop (𝓝 0) := by
  refine Tendsto.div_atTop (a := c + G ^ 2 * ∑' j, η j ^ 2) ?_ ?_
  · exact tendsto_const_nhds.add (tendsto_const_nhds.mul
      (hsq.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))
  · exact Tendsto.const_mul_atTop two_pos
      (((not_summable_iff_tendsto_nat_atTop_of_nonneg hη).1 hdiv).comp (tendsto_add_atTop_nat 1))

/-- With the steps `1 / (i + 1)`, the best value `min_{i ≤ k} |x i|` of the subgradient method on
the absolute value tends to the minimum `0`, from every start. -/
theorem tendsto_inf'_absSubgradientMethod (x₀ : ℝ) :
    Tendsto (fun k ↦ (range (k + 1)).inf' nonempty_range_add_one fun i ↦
      |absSubgradientMethod (fun i ↦ 1 / ((i : ℝ) + 1)) x₀ i|) atTop (𝓝 0) := by
  -- The steps `1 / (i + 1)` have a divergent sum and a convergent sum of squares.
  have hdiv : ¬Summable fun i : ℕ ↦ 1 / ((i : ℝ) + 1) := fun h ↦
    lt_irrefl 1 ((Real.summable_one_div_nat_add_pow_iff 1 (k := 1)).1 (by simpa using h))
  have hsq : Summable fun i : ℕ ↦ 1 / ((i : ℝ) + 1) ^ 2 :=
    (Real.summable_one_div_nat_add_pow_iff 1).2 one_lt_two
  have h := subgradientMethod_tendsto_inf' (f := fun z : ℝ ↦ |z|) (u := 0)
    (g := fun i ↦ Real.sign (absSubgradientMethod (fun i ↦ 1 / ((i : ℝ) + 1)) x₀ i))
    (fun i ↦ absSubgradientMethod_succ _ _ i) (fun i ↦ by positivity) hdiv
    (hsq.of_nonneg_of_le (fun i ↦ by positivity) fun i ↦
      (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) (norm_sign_le_one _))).trans_eq (by rw [div_pow, one_pow]))
    (fun i ↦ abs_add_inner_sign_le _ 0) fun i ↦ by simp
  simpa using h

end TauCeti.Examples.SubgradientMethod
