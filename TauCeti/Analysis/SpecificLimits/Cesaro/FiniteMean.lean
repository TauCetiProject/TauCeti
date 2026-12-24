/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Convex.FiniteMean
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.Topology.Order.PartialSups

/-!
# Limits of running means and second moments

Convergence of the running second moments controls all deviations from the running mean
on the square root scale. If the means also converge, the limiting variance is nonnegative.

## Main results

* `TauCeti.tendsto_sqrt_partialSups_sq_div`: if the averages of the squares converge, the running
  maxima of the squares are `o(n)`.
* `TauCeti.abs_inv_sqrt_mul_le_sqrt_div`: the pointwise bound `|t| / √s ≤ √(B / s)` for `t² ≤ B`
  that turns this into a bound on the normalized terms.
* `TauCeti.eventually_abs_inv_sqrt_mul_sub_finiteMean_lt`: the normalized deviations from the
  running mean tend to `0` uniformly.
* `TauCeti.sub_sq_nonneg_of_tendsto_finiteMean`: the limiting variance is nonnegative.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

variable {x : ℕ → ℝ} {a b : ℝ}

/-- A real number whose square is at most `B` is at most `√(B / s)` in absolute value after
division by `√s`. For `s ≤ 0` the left side is `0`. -/
theorem abs_inv_sqrt_mul_le_sqrt_div {s t B : ℝ} (h : t ^ 2 ≤ B) :
    |(√s)⁻¹ * t| ≤ √(B / s) := by
  rcases le_or_gt s 0 with hs | hs
  · simp [Real.sqrt_eq_zero'.2 hs]
  replace hs := hs.le
  refine Real.abs_le_sqrt ?_
  rw [Real.inv_sqrt_mul_sq hs]
  exact div_le_div_of_nonneg_right h hs

/-- If the averages of the squares of a real sequence converge, then the running maxima of the
squares are `o(n)`: `√(max_{i ≤ n} x i ^ 2 / n) → 0`. -/
theorem tendsto_sqrt_partialSups_sq_div
    (hb : Tendsto (fun n : ℕ ↦ finiteMean ℝ fun i : Fin n ↦ x i ^ 2) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ √(partialSups (fun i ↦ x i ^ 2) n / n)) atTop (𝓝 0) := by
  have hterm : Tendsto (fun n : ℕ ↦ x n ^ 2 / n) atTop (𝓝 0) := by
    have hb' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x i ^ 2) atTop (𝓝 b) := by
      simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin,
        Fin.sum_univ_eq_sum_range fun i ↦ x i ^ 2] using hb
    simpa only [smul_eq_mul, inv_mul_eq_div] using tendsto_inv_smul_of_cesaro hb'
  simpa only [Real.sqrt_zero] using hterm.partialSups_div.sqrt

/-- If the averages of the squares of a real sequence converge, then the normalized deviations
`(√n)⁻¹ (x i - mₙ)`, `i < n`, from the running mean `mₙ` tend to `0` uniformly in `i`. -/
theorem eventually_abs_inv_sqrt_mul_sub_finiteMean_lt
    (hb : Tendsto (fun n : ℕ ↦ finiteMean ℝ fun i : Fin n ↦ x i ^ 2) atTop (𝓝 b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      |(√n)⁻¹ * (x i - finiteMean ℝ fun j : Fin n ↦ x j)| < ε := by
  have hlim := (tendsto_sqrt_partialSups_sq_div hb).add
    (hb.div_atTop tendsto_natCast_atTop_atTop).sqrt
  rw [Real.sqrt_zero, add_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hε] with n hn i
  rw [mul_sub]
  refine ((abs_sub _ _).trans (add_le_add ?_ ?_)).trans_lt hn
  · exact abs_inv_sqrt_mul_le_sqrt_div (le_partialSups_of_le (fun j ↦ x j ^ 2) i.is_lt.le)
  · exact abs_inv_sqrt_mul_le_sqrt_div (sq_finiteMean_le _)

/-- The limit of the averages of the squares is at least the square of the limit of the
averages. -/
theorem sub_sq_nonneg_of_tendsto_finiteMean
    (ha : Tendsto (fun n : ℕ ↦ finiteMean ℝ fun i : Fin n ↦ x i) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ ↦ finiteMean ℝ fun i : Fin n ↦ x i ^ 2) atTop (𝓝 b)) :
    0 ≤ b - a ^ 2 :=
  sub_nonneg.2 (le_of_tendsto_of_tendsto' (ha.pow 2) hb fun _ ↦ sq_finiteMean_le _)

end TauCeti
