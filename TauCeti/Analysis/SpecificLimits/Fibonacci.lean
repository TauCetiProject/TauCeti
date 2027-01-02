/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# Growth of the Fibonacci numbers

Mathlib's `Mathlib.Analysis.SpecificLimits.Fibonacci` computes the limit of the ratio of
consecutive Fibonacci numbers. This file records the cruder fact that the Fibonacci numbers
themselves tend to infinity, which follows from `n ≤ fib n + 1`, and the consequence that
`1 / fib (n + 1) ^ 2 → 0`, the rate at which the cylinders of the Gauss map shrink.

It also records their exponential growth rate: from the bounds
`φ ^ n ≤ fib (n + 2) ≤ φ ^ (n + 1)` for the golden ratio `φ`, proved in
`TauCeti.NumberTheory.Real.GoldenRatio`, the `n`-th roots of the Fibonacci numbers tend to `φ`. This
is the growth rate of the degrees of the iterates of the Fibonacci map `[yz : xy : z²]` of the
projective plane.

## Main statements

* `Nat.tendsto_fib_atTop`: `fib n → ∞` as `n → ∞`.
* `Nat.tendsto_inv_fib_add_one_sq_atTop_nhds_zero`: `1 / fib (n + 1) ^ 2 → 0` as `n → ∞`.
* `Real.tendsto_fib_add_rpow_one_div_natCast_atTop`: `fib (n + k) ^ (1 / n) → φ` as `n → ∞`, for
  every `k`.
-/

public section

open Filter
open scoped Topology goldenRatio

namespace Nat

/-- The Fibonacci numbers tend to infinity. -/
theorem tendsto_fib_atTop : Tendsto fib atTop atTop :=
  tendsto_atTop_mono (fun n => by have := le_fib_add_one n; omega) (tendsto_sub_atTop_nat 1)

/-- The reciprocal squares `1 / fib (n + 1) ^ 2` of the Fibonacci numbers tend to zero. -/
theorem tendsto_inv_fib_add_one_sq_atTop_nhds_zero :
    Tendsto (fun n : ℕ => ((fib (n + 1) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_fib_atTop.comp (tendsto_add_atTop_nat 1))))

end Nat

namespace Real

/-- **The `n`-th roots of the Fibonacci numbers tend to the golden ratio**: for every `k`,
`fib (n + k) ^ (1 / n) → φ` as `n → ∞`. -/
theorem tendsto_fib_add_rpow_one_div_natCast_atTop (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (Nat.fib (n + k) : ℝ) ^ (1 / n : ℝ)) atTop (𝓝 φ) := by
  -- For `n ≥ 2`, write `n + k = m + 2`; then `φ ^ m ≤ fib (n + k) ≤ φ ^ (m + 1)`.
  have hφ := goldenRatio_pos
  have hpow {n m : ℕ} (hm : n + k = m + 2) :
      φ ^ n * (φ ^ k / φ ^ 2) = φ ^ m ∧ φ ^ n * (φ ^ k / φ) = φ ^ (m + 1) := by
    have h : φ ^ n * φ ^ k = φ ^ m * φ ^ 2 := by rw [← pow_add, ← pow_add, hm]
    have hφ0 := hφ.ne'
    -- `field_simp` would unfold `φ`, so treat it as a variable.
    generalize φ = x at h hφ0 ⊢
    constructor <;> field_simp <;> linear_combination h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_pow_mul_const_rpow_one_div_natCast_atTop hφ.le (by positivity : φ ^ k / φ ^ 2 ≠ 0))
    (tendsto_pow_mul_const_rpow_one_div_natCast_atTop hφ.le (by positivity : φ ^ k / φ ≠ 0)) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨m, hm⟩ : ∃ m, n + k = m + 2 := ⟨n + k - 2, by omega⟩
    rw [hm]
  · rw [(hpow hm).1]
    exact rpow_le_rpow (by positivity) (goldenRatio_pow_le_fib_add_two m) (by positivity)
  · rw [(hpow hm).2]
    exact rpow_le_rpow (Nat.cast_nonneg _) (fib_add_one_le_goldenRatio_pow _) (by positivity)

end Real
