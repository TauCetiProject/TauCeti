/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# Differences of standard basis vectors of Euclidean space

The standard basis vectors `EuclideanSpace.single i 1` are orthonormal, so two distinct ones are at
distance `√2`.

## Main statements

* `EuclideanSpace.norm_single_one_sub_single_one` — for `i ≠ j`, the difference `e_j - e_i` has
  norm `√2`.
-/

public section

namespace EuclideanSpace

/-- The difference of two distinct standard basis vectors has norm `√2`. -/
@[simp]
theorem norm_single_one_sub_single_one {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) : ‖single j (1 : 𝕜) - single i 1‖ = √2 :=
  orthonormal_single.norm_sub_eq_sqrt_two hij.symm

end EuclideanSpace
