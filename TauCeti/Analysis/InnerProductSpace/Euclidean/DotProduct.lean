/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dot products and absolute values of real Euclidean coordinates

A real vector `v : ι → ℝ` is read as a point `WithLp.toLp 2 v` of Euclidean space. Taking the
absolute values of its coordinates does not change its Euclidean norm, the norm is monotone in
these absolute values, and the Cauchy–Schwarz
inequality bounds the dot product `v ⬝ᵥ w` by the product of the Euclidean norms. These are the
forms in which rounding-error bounds, stated entrywise with absolute values, are converted to
bounds in the Euclidean norm.

## Main results

* `EuclideanSpace.norm_toLp_abs`: `‖|v|‖₂ = ‖v‖₂`.
* `EuclideanSpace.norm_toLp_le_norm_toLp_of_abs_le`: the Euclidean norm is monotone in the
  absolute values of the coordinates.
* `EuclideanSpace.abs_dotProduct_le_norm_toLp_mul_norm_toLp`: `|v ⬝ᵥ w| ≤ ‖v‖₂ ‖w‖₂`.
-/

public section

open Matrix

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- Taking the absolute values of the coordinates preserves the Euclidean norm. -/
@[simp]
theorem norm_toLp_abs (v : ι → ℝ) : ‖WithLp.toLp 2 |v|‖ = ‖WithLp.toLp 2 v‖ := by
  simp [EuclideanSpace.norm_eq]

/-- The Euclidean norm is monotone in the absolute values of the coordinates. -/
theorem norm_toLp_le_norm_toLp_of_abs_le {v w : ι → ℝ} (h : ∀ i, |v i| ≤ |w i|) :
    ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ sq_le_sq.2 (h i)

/-- **Cauchy–Schwarz inequality** for the dot product of real vectors, with Euclidean norms. -/
theorem abs_dotProduct_le_norm_toLp_mul_norm_toLp (v w : ι → ℝ) :
    |v ⬝ᵥ w| ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 w‖ := by
  have := abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at this

end EuclideanSpace
