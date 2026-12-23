/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NonlinearEquations.DennisMore
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Example: a fixed matrix that fails the Dennis–Moré condition

This file checks the Dennis–Moré characterization `HasStrictFDerivAt.superlinear_iff_dennisMore`
on the scalar map `f(x) = x + x²` with the zero `x⋆ = 0`, where `f'(0) = 1`, driven by the
constant map `B_k = 2 = 2 f'(0)`. The iteration `x_(k+1) = x_k - f(x_k) / 2 = (x_k - x_k²) / 2`
from `x₀ = 1 / 2` (`seq`) converges to `0` (`tendsto_seq`), but only linearly: the ratio of
successive errors is `(1 - x_k) / 2`, which tends to `1 / 2` (`tendsto_ratio`). The quotient
`|(B_k - f'(0)) s_k| / |s_k|` of the Dennis–Moré condition is `1` for every `k`
(`dennisMore_quotient_eq_one`), so neither side of the characterization holds, and the theorem
recovers that the convergence is not superlinear (`not_superlinear`).

All declarations are in the namespace `TauCeti.Examples.DennisMore`.

## References

* J. E. Dennis, Jr. and J. J. Moré, *A characterization of superlinear convergence and its
  application to quasi-Newton methods*, Math. Comp. 28 (1974), 549–560, Theorem 2.2.
-/

public section

open ContinuousLinearMap Filter
open scoped Topology

namespace TauCeti.Examples.DennisMore

/-- The map `f(x) = x + x²`, with the zero `0` and `f'(0) = 1`. -/
def f (x : ℝ) : ℝ := x + x ^ 2

theorem f_def (x : ℝ) : f x = x + x ^ 2 := f.eq_def x

/-- `f` is strictly differentiable at `0` with derivative `1`. -/
theorem hasStrictFDerivAt_f : HasStrictFDerivAt f (toSpanSingleton ℝ (1 : ℝ)) 0 := by
  have h := (hasStrictDerivAt_id (0 : ℝ)).add (hasStrictDerivAt_pow 2 (0 : ℝ))
  norm_num at h
  exact h

/-- The iteration `x_(k+1) = x_k - f(x_k) / 2 = (x_k - x_k²) / 2` from `x₀ = 1 / 2`, driven by
the constant map `B_k = 2`. -/
noncomputable def seq : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => (seq k - seq k ^ 2) / 2

@[simp] theorem seq_zero : seq 0 = 1 / 2 := seq.eq_1

theorem seq_succ (k : ℕ) : seq (k + 1) = (seq k - seq k ^ 2) / 2 := seq.eq_2 k

/-- The iterates are positive and at most `(1 / 2) ^ (k + 1)`. -/
theorem seq_pos_and_le (k : ℕ) : 0 < seq k ∧ seq k ≤ (1 / 2) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    have hlt : seq k < 1 := h1.trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    rw [seq_succ, pow_succ _ (k + 1)]
    constructor <;> nlinarith

theorem seq_pos (k : ℕ) : 0 < seq k := (seq_pos_and_le k).1

/-- The iterates converge to the zero `0` of `f`. -/
theorem tendsto_seq : Tendsto seq atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (seq_pos k).le) (fun k ↦ (seq_pos_and_le k).2) ?_
  simpa [Function.comp_def] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp (tendsto_add_atTop_nat 1)

/-- The steps satisfy the quasi-Newton equation `2 s_k = -f(x_k)`. -/
theorem toSpanSingleton_two_apply_sub (k : ℕ) :
    toSpanSingleton ℝ (2 : ℝ) (seq (k + 1) - seq k) = -f (seq k) := by
  rw [toSpanSingleton_apply, seq_succ, f_def, smul_eq_mul]
  ring

/-- The convergence is only linear: the ratio of successive errors tends to `1 / 2`. -/
theorem tendsto_ratio : Tendsto (fun k ↦ ‖seq (k + 1) - 0‖ / ‖seq k - 0‖) atTop (𝓝 (1 / 2)) := by
  have h : ∀ k, ‖seq (k + 1) - 0‖ / ‖seq k - 0‖ = (1 - seq k) / 2 := fun k ↦ by
    have hk := seq_pos k
    have hk1 := seq_pos (k + 1)
    rw [sub_zero, sub_zero, Real.norm_of_nonneg hk.le, Real.norm_of_nonneg hk1.le, seq_succ]
    field_simp
  simp_rw [h]
  simpa using (tendsto_seq.const_sub 1).div_const 2

/-- The quotient of the Dennis–Moré condition for `B_k = 2` and `f'(0) = 1` is `1` for every
`k`. -/
theorem dennisMore_quotient_eq_one (k : ℕ) :
    ‖(toSpanSingleton ℝ (2 : ℝ) - toSpanSingleton ℝ (1 : ℝ)) (seq (k + 1) - seq k)‖ /
      ‖seq (k + 1) - seq k‖ = 1 := by
  have hs : seq (k + 1) - seq k ≠ 0 := by
    have := seq_pos k
    rw [seq_succ]
    nlinarith
  rw [sub_apply, toSpanSingleton_apply, toSpanSingleton_apply, smul_eq_mul, smul_eq_mul,
    show ∀ a : ℝ, a * 2 - a * 1 = a from fun a ↦ by ring]
  exact div_self (norm_ne_zero_iff.2 hs)

/-- The Dennis–Moré characterization recovers that the convergence is not superlinear. -/
theorem not_superlinear :
    ¬Tendsto (fun k ↦ ‖seq (k + 1) - 0‖ / ‖seq k - 0‖) atTop (𝓝 0) := by
  intro h
  have hdm := (hasStrictFDerivAt_f.superlinear_iff_dennisMore (B := fun _ ↦ toSpanSingleton ℝ 2)
    (isInvertible_toSpanSingleton_iff.2 one_ne_zero)
    (.of_forall toSpanSingleton_two_apply_sub) tendsto_seq
    (.of_forall fun k ↦ (seq_pos k).ne')).1 ⟨h, by simp [f_def]⟩
  simp_rw [dennisMore_quotient_eq_one] at hdm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hdm)

end TauCeti.Examples.DennisMore
