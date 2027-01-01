/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# Gram matrices of single columns

For a vector `u` over `ℝ` or `ℂ`, the Gram matrix of the matrix with the single column `u` is the
scalar `∑ i, ‖u i‖ ^ 2`. If these squared norms converge along a family of vectors, whose lengths
may vary, then so do the Gram matrices.

## Main results

* `Matrix.conjTranspose_replicateCol_mul_replicateCol_self`: the Gram matrix of a single column.
* `Matrix.tendsto_conjTranspose_replicateCol_mul_replicateCol_self`: limits of such Gram matrices.
-/

public section

open Filter Topology

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Unique ι] [DecidableEq ι]

/-- The Gram matrix of the single column `u` is the scalar `∑ i, ‖u i‖ ^ 2`. In particular it is `1`
for a unit vector `u`. -/
theorem conjTranspose_replicateCol_mul_replicateCol_self {n : Type*} [Fintype n] (u : n → 𝕜) :
    (replicateCol ι u)ᴴ * replicateCol ι u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : 𝕜) • 1 := by
  rw [conjTranspose_replicateCol_mul_replicateCol, ofReal_sum_norm_sq_eq_dotProduct_star_self]

/-- If the squared norms `∑ i, ‖u k i‖ ^ 2` of vectors `u k` tend to `c`, then the Gram matrices of
the single columns `u k` tend to `c • 1`. The lengths of the vectors may depend on `k`. -/
theorem tendsto_conjTranspose_replicateCol_mul_replicateCol_self {κ : Type*} {l : Filter κ}
    {n : κ → Type*} [∀ k, Fintype (n k)] {u : ∀ k, n k → 𝕜} {c : ℝ}
    (h : Tendsto (fun k ↦ ∑ i, ‖u k i‖ ^ 2) l (𝓝 c)) :
    Tendsto (fun k ↦ (replicateCol ι (u k))ᴴ * replicateCol ι (u k)) l (𝓝 ((c : 𝕜) • 1)) := by
  simp only [conjTranspose_replicateCol_mul_replicateCol_self]
  exact ((RCLike.continuous_ofReal.tendsto c).comp h).smul_const 1

end Matrix
