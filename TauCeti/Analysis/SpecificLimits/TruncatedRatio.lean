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

/-- A normalized truncated natural subtraction and its difference from one have norm
at most one, including when the denominator is zero. -/
theorem norm_natCast_sub_div_natCast_bounds {𝕜 : Type*} [RCLike 𝕜] (N m : ℕ) :
    ‖((N - m : ℕ) : 𝕜) / N‖ ≤ 1 ∧ ‖((N - m : ℕ) : 𝕜) / N - 1‖ ≤ 1 := by
  have h0 : 0 ≤ ((N - m : ℕ) : ℝ) / N := by positivity
  have h1 : ((N - m : ℕ) : ℝ) / N ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le N m) (by positivity)
  have hc : ((N - m : ℕ) : 𝕜) / N =
      ((((N - m : ℕ) : ℝ) / N : ℝ) : 𝕜) := by simp
  rw [hc, RCLike.norm_ofReal, abs_of_nonneg h0,
    ← RCLike.ofReal_one (K := 𝕜), ← RCLike.ofReal_sub, RCLike.norm_ofReal]
  exact ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- For a fixed natural offset, normalized truncated natural subtraction tends to one. -/
theorem tendsto_natCast_sub_div_natCast {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N - m : ℕ) : 𝕜) / N) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat m]
  simpa using tendsto_natCast_div_add_atTop (m : 𝕜)

end TauCeti
