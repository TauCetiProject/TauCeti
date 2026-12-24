/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Normalized truncated natural subtraction

In a normed division ring with norm-preserving integer casts, the ratios
`(N - m : ℕ) / N` have norm at most one. For each fixed
natural offset `m`, these ratios tend to one in a topological division semiring.
These estimates control triangular Fourier multipliers and their approximation errors.
-/

public section

namespace TauCeti

open Filter
open scoped Topology

/-- A normalized truncated natural subtraction has norm at most one,
including when the denominator is zero. -/
theorem norm_natCast_sub_div_natCast_le_one {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [NormSMulClass ℤ 𝕜] (N m : ℕ) :
    ‖((N - m : ℕ) : 𝕜) / N‖ ≤ 1 := by
  rw [norm_div, norm_natCast, norm_natCast]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le N m) (by positivity)

/-- For a fixed natural offset, normalized truncated natural subtraction tends to one. -/
theorem tendsto_natCast_sub_div_natCast {𝕜 : Type*} [DivisionSemiring 𝕜]
    [TopologicalSpace 𝕜] [CharZero 𝕜] [ContinuousSMul ℚ≥0 𝕜] [IsTopologicalSemiring 𝕜]
    [ContinuousInv₀ 𝕜] (m : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N - m : ℕ) : 𝕜) / N) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat m]
  simpa using tendsto_natCast_div_add_atTop (m : 𝕜)

end TauCeti
