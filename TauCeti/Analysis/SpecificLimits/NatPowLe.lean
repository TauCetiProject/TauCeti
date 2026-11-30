/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Comparing natural numbers up to a subexponential factor

If `mᴺ ≤ 2 ^ (f N) * nᴺ` for every `N`, where the exponents grow sublinearly, `f N / N → 0`,
then `m ≤ n`: a subexponential factor cannot make up for a larger base. This is how the
asymptotic preorder of a Strassen preorder is seen to order the natural numbers as `ℕ` does.

## Main results

* `Nat.le_of_forall_pow_le_two_pow_mul`: `mᴺ ≤ 2 ^ (f N) * nᴺ` for all `N`, with `f N / N → 0`,
  implies `m ≤ n`.
-/

public section

open Filter Topology

namespace Nat

/-- If `mᴺ ≤ 2 ^ (f N) * nᴺ` for every `N`, with `f` sublinear, then `m ≤ n`. -/
theorem le_of_forall_pow_le_two_pow_mul {m n : ℕ} {f : ℕ → ℕ}
    (hf : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 0)) (h : ∀ N, m ^ N ≤ 2 ^ f N * n ^ N) :
    m ≤ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h 1
  -- Taking logarithms, `log m ≤ (f N / N) * log 2 + log n` for every `N ≥ 1`.
  have key : ∀ N : ℕ, 0 < N → Real.log m ≤ (f N : ℝ) / N * Real.log 2 + Real.log n := by
    intro N hN
    have h₁ : (m : ℝ) ^ N ≤ 2 ^ f N * (n : ℝ) ^ N := by exact_mod_cast h N
    have h₂ := Real.log_le_log (by positivity) h₁
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at h₂
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_mul_eq_mul_div, div_add' _ _ _ hN'.ne', le_div_iff₀ hN']
    linarith
  have hlim : Tendsto (fun N : ℕ => (f N : ℝ) / N * Real.log 2 + Real.log n) atTop
      (𝓝 (Real.log n)) := by
    simpa using (hf.mul_const (Real.log 2)).add_const (Real.log n)
  have hlog := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono key)
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).1 hlog

end Nat
