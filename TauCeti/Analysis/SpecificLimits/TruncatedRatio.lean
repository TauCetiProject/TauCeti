/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Normalized truncated natural subtraction

For real or complex scalars, the ratios `(N - m : ℕ) / N` and their differences from one
have norm at most one. For each fixed natural offset `m`, these ratios tend to one.
These estimates control triangular Fourier multipliers and their approximation errors.
-/

public section

namespace TauCeti

open Filter
open scoped Topology

/-- Casting truncated natural subtraction of an integer's absolute value gives the
nonnegative part of the corresponding real difference. -/
theorem natCast_sub_natAbs_eq_max (N : ℕ) (k : ℤ) :
    ((N - k.natAbs : ℕ) : ℝ) = max 0 ((N : ℝ) - |(k : ℝ)|) := by
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  by_cases hk : k.natAbs ≤ N
  · rw [Nat.cast_sub hk, max_eq_right (sub_nonneg.mpr (by exact_mod_cast hk))]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hk), Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge hk))]

/-- A normalized truncated natural subtraction has norm at most one,
including when the denominator is zero. -/
theorem norm_natCast_sub_div_natCast_le_one {𝕜 : Type*} [RCLike 𝕜] (N m : ℕ) :
    ‖((N - m : ℕ) : 𝕜) / N‖ ≤ 1 := by
  have h0 : 0 ≤ ((N - m : ℕ) : ℝ) / N := by positivity
  have hc : ((N - m : ℕ) : 𝕜) / N =
      ((((N - m : ℕ) : ℝ) / N : ℝ) : 𝕜) := by simp
  rw [hc, RCLike.norm_ofReal, abs_of_nonneg h0]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le N m) (by positivity)

/-- The difference between a normalized truncated natural subtraction and one has norm
at most one, including when the denominator is zero. -/
theorem norm_natCast_sub_div_natCast_sub_one_le_one {𝕜 : Type*} [RCLike 𝕜] (N m : ℕ) :
    ‖((N - m : ℕ) : 𝕜) / N - 1‖ ≤ 1 := by
  have h0 : 0 ≤ ((N - m : ℕ) : ℝ) / N := by positivity
  have h1 := norm_natCast_sub_div_natCast_le_one (𝕜 := ℝ) N m
  rw [Real.norm_eq_abs, abs_of_nonneg h0] at h1
  have hc : ((N - m : ℕ) : 𝕜) / N =
      ((((N - m : ℕ) : ℝ) / N : ℝ) : 𝕜) := by simp
  rw [hc, ← RCLike.ofReal_one (K := 𝕜), ← RCLike.ofReal_sub, RCLike.norm_ofReal]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- For a fixed natural offset, normalized truncated natural subtraction tends to one. -/
theorem tendsto_natCast_sub_div_natCast {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N - m : ℕ) : 𝕜) / N) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat m]
  simpa using tendsto_natCast_div_add_atTop (m : 𝕜)

end TauCeti
