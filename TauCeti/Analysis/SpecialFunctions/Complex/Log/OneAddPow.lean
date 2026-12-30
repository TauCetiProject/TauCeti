/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The limit of `(1 + gᵢ)^Nᵢ` along a filter

Mathlib's `Complex.tendsto_one_add_pow_exp_of_tendsto` and its real version state that
`(1 + g n)^n → exp t` when `n g(n) → t`. Here the exponent `N i` is any natural number tending to
infinity along a filter, and `g i` need not be a function of `N i`. This is the form needed for
triangular arrays, where the exponent is the number of summands in a row and `1 + g i` depends on
the row.

## Main results

* `Complex.tendsto_one_add_pow_exp_of_tendsto_mul`: if `N i → ∞` and `N i * g i → t`, then
  `(1 + g i)^N i → exp t`;
* `Real.tendsto_one_add_pow_exp_of_tendsto_mul`: the same in `ℝ`.
-/

public section

open Filter Asymptotics
open scoped Topology

/-- If the natural numbers `N i` tend to infinity along a filter and `N i * g i → t` in `ℂ`, then
`(1 + g i) ^ N i → exp t`.

The proof adapts those of Mathlib's `Complex.tendsto_mul_log_one_add_of_tendsto` and
`Complex.tendsto_one_add_cpow_exp_of_tendsto`, which treat `(1 + g x) ^ x` as `x → ∞` in `ℝ`. -/
theorem Complex.tendsto_one_add_pow_exp_of_tendsto_mul {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {g : ι → ℂ} {t : ℂ} (hN : Tendsto N l atTop) (hg : Tendsto (fun i ↦ N i * g i) l (𝓝 t)) :
    Tendsto (fun i ↦ (1 + g i) ^ N i) l (𝓝 (exp t)) := by
  have hg0 : Tendsto g l (𝓝 0) :=
    tendsto_zero_of_isBoundedUnder_smul_of_tendsto_cobounded hg.norm.isBoundedUnder_le
      ((tendsto_natCast_atTop_cobounded (α := ℂ)).comp hN)
  -- `N log (1 + g) - N g = O(N g²)`, and `N g² = (N g) g → 0`.
  have hlog : Tendsto (fun i ↦ N i * (log (1 + g i) - g i)) l (𝓝 0) := by
    refine ((isBigO_refl (fun i ↦ (N i : ℂ)) l).mul
      (log_sub_self_isBigO.comp_tendsto hg0)).trans_tendsto ?_
    simpa only [mul_zero, mul_assoc, pow_two, Function.comp_apply] using hg.mul hg0
  have hsum := (Complex.continuous_exp.tendsto _).comp (hlog.add hg)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hg0.eventually_ne (show (0 : ℂ) ≠ -1 by simp)] with i hi
  have h1 : 1 + g i ≠ 0 := fun h ↦ hi (by linear_combination h)
  rw [Function.comp_apply, show (N i : ℂ) * (log (1 + g i) - g i) + N i * g i =
    N i * log (1 + g i) by ring, exp_natCast_mul, exp_log h1]

/-- If the natural numbers `N i` tend to infinity along a filter and `N i * g i → t` in `ℝ`, then
`(1 + g i) ^ N i → exp t`. -/
theorem Real.tendsto_one_add_pow_exp_of_tendsto_mul {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {g : ι → ℝ} {t : ℝ} (hN : Tendsto N l atTop) (hg : Tendsto (fun i ↦ N i * g i) l (𝓝 t)) :
    Tendsto (fun i ↦ (1 + g i) ^ N i) l (𝓝 (exp t)) := by
  rw [← tendsto_ofReal_iff] at hg ⊢
  push_cast at hg ⊢
  exact Complex.tendsto_one_add_pow_exp_of_tendsto_mul hN hg
