/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Analysis.SpecialFunctions.Log.NatCastAdd
import TauCeti.Analysis.SpecificLimits.Cesaro.Tauberian

/-!
# Convergent logarithmic means

For a real sequence `μ`, the *logarithmic means* are `(log (N + 2))⁻¹ ∑_(j ≤ N) μⱼ`. This file
records what their convergence forces: the arithmetic means of `μ` tend to `0`, and if `μ` is
moreover antitone then `μ` itself tends to `0`, so that every `μⱼ` is nonnegative.

## Main declarations

* `TauCeti.tendsto_sum_div_nhds_zero_of_tendsto_sum_div_log`: if the logarithmic means converge,
  then the arithmetic means tend to `0`.
* `Antitone.tendsto_zero_of_tendsto_sum_div_log`: an antitone sequence with convergent logarithmic
  means tends to `0`.
* `Antitone.nonneg_of_tendsto_sum_div_log`: an antitone sequence with convergent logarithmic means
  is nonnegative.
-/

public section

open Filter Topology Finset Real

namespace TauCeti

variable {μ : ℕ → ℝ} {L : ℝ}

/-- If the logarithmic means converge, then the arithmetic means tend to `0`. -/
theorem tendsto_sum_div_nhds_zero_of_tendsto_sum_div_log
    (h : Tendsto (fun N : ℕ ↦ (∑ j ∈ range (N + 1), μ j) / log ((N : ℝ) + 2)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (∑ j ∈ range (N + 1), μ j) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ ↦ log ((N : ℝ) + 2) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_add_div_add_atTop 2 1 1).comp tendsto_natCast_atTop_atTop
  have := h.mul hlog
  rw [mul_zero] at this
  exact this.congr fun N ↦ div_mul_div_cancel₀ (Real.log_natCast_add_pos one_lt_two N).ne'

/-- If the logarithmic means of an antitone sequence converge, then the sequence tends to `0`. -/
theorem _root_.Antitone.tendsto_zero_of_tendsto_sum_div_log (hμ : Antitone μ)
    (h : Tendsto (fun N : ℕ ↦ (∑ j ∈ range (N + 1), μ j) / log ((N : ℝ) + 2)) atTop (𝓝 L)) :
    Tendsto μ atTop (𝓝 0) := by
  have hc : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ range N, -μ i) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have hneg := (tendsto_sum_div_nhds_zero_of_tendsto_sum_div_log h).neg
    rw [neg_zero] at hneg
    refine hneg.congr fun N ↦ ?_
    rw [sum_neg_distrib, Nat.cast_add_one]
    ring
  simpa using (tendsto_of_cesaro_of_sub_le (K := 0) hc fun j k _ hjk ↦ by simpa using hμ hjk).neg

/-- If the logarithmic means of an antitone sequence converge, then the sequence is nonnegative. -/
theorem _root_.Antitone.nonneg_of_tendsto_sum_div_log (hμ : Antitone μ)
    (h : Tendsto (fun N : ℕ ↦ (∑ j ∈ range (N + 1), μ j) / log ((N : ℝ) + 2)) atTop (𝓝 L))
    (k : ℕ) : 0 ≤ μ k :=
  hμ.le_of_tendsto (hμ.tendsto_zero_of_tendsto_sum_div_log h) k

end TauCeti
