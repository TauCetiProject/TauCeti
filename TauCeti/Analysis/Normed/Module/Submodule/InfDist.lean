/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Distance to a submodule

The distance from a point to a submodule is at most its norm (`Submodule.infDist_le_norm`).
Over a normed division ring, this distance is absolutely homogeneous (`Submodule.infDist_smul`).
-/

public section

namespace Submodule

open Metric
open scoped Pointwise

variable {𝕜 E : Type*} [SeminormedAddCommGroup E]

/-- The distance from a point to a submodule is at most the norm of the point, since the
submodule contains `0`. -/
theorem infDist_le_norm [Semiring 𝕜] [Module 𝕜 E] (W : Submodule 𝕜 E) (x : E) :
    infDist x (W : Set E) ≤ ‖x‖ := by
  simpa using infDist_le_dist_of_mem (x := x) W.zero_mem

/-- The distance to a submodule is absolutely homogeneous: the distance from `c • x` to `W` is
`‖c‖` times the distance from `x` to `W`. -/
theorem infDist_smul [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (W : Submodule 𝕜 E) (c : 𝕜) (x : E) :
    infDist (c • x) (W : Set E) = ‖c‖ * infDist x (W : Set E) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, norm_zero, zero_mul, infDist_zero_of_mem W.zero_mem]
  · have hW : c • (W : Set E) = W := by
      ext y
      simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hc, SetLike.mem_coe,
        W.smul_mem_iff (inv_ne_zero hc)]
    rw [← _root_.infDist_smul₀, hW]

end Submodule
