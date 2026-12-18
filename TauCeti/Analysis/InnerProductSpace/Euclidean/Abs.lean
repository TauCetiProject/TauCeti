/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Entrywise absolute values and the Euclidean norm

The Euclidean norm of a real coordinate vector depends only on the absolute values of its
entries, and it is monotone in them. Together with Cauchy–Schwarz for the dot product `⬝ᵥ`, these
are the facts that turn entrywise rounding error bounds into normwise ones.

## Main results

* `EuclideanSpace.norm_toLp_abs`: `‖|z|‖₂ = ‖z‖₂`.
* `EuclideanSpace.norm_toLp_le_of_abs_le`: an entrywise bound `|zᵢ| ≤ |wᵢ|` gives
  `‖z‖₂ ≤ ‖w‖₂`.
* `EuclideanSpace.abs_dotProduct_le_norm_toLp_mul`: Cauchy–Schwarz, `|w ⬝ᵥ x| ≤ ‖w‖₂ ‖x‖₂`.
-/

public section

open Matrix

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- The Euclidean norm of `|z|` is that of `z`. -/
theorem norm_toLp_abs (z : ι → ℝ) : ‖WithLp.toLp 2 |z|‖ = ‖WithLp.toLp 2 z‖ := by
  simp [EuclideanSpace.norm_eq]

/-- An entrywise bound `|zᵢ| ≤ |wᵢ|` bounds the Euclidean norms. -/
theorem norm_toLp_le_of_abs_le {z w : ι → ℝ} (h : ∀ i, |z i| ≤ |w i|) :
    ‖WithLp.toLp 2 z‖ ≤ ‖WithLp.toLp 2 w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ sq_le_sq.2 (h i)

/-- Cauchy–Schwarz for `⬝ᵥ`: `|w ⬝ᵥ x| ≤ ‖w‖₂ ‖x‖₂`. -/
theorem abs_dotProduct_le_norm_toLp_mul (w x : ι → ℝ) :
    |w ⬝ᵥ x| ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 x‖ := by
  have := abs_real_inner_le_norm (WithLp.toLp 2 w) (WithLp.toLp 2 x)
  rwa [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at this

end EuclideanSpace
