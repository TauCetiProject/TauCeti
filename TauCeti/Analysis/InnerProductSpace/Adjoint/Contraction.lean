/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Fixed vectors of a contraction and its adjoint

A contraction `T` of a Hilbert space and its adjoint have the same fixed vectors. Hence the
orthogonal complement of the range of `T - 1`, which is the kernel of `T† - 1`, is the fixed space
of `T`. This is the step of von Neumann's mean ergodic theorem that uses the inner product; the
argument is the one in Mathlib's proof of
`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`.

## Main results

* `ContinuousLinearMap.adjoint_apply_eq_self_of_apply_eq_self`: a vector fixed by a contraction is
  fixed by its adjoint.
* `ContinuousLinearMap.orthogonal_range_sub_one`: for a contraction `T`, the orthogonal complement
  of the range of `T - 1` is the fixed space of `T`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- A vector fixed by a contraction of a Hilbert space is fixed by its adjoint. -/
theorem adjoint_apply_eq_self_of_apply_eq_self {T : E →L[𝕜] E}
    (hT : ‖T‖ ≤ 1) {x : E} (hx : T x = x) : adjoint T x = x := by
  refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := 𝕜) ?_ ?_
  · simpa using (adjoint T).le_of_opNorm_le ((adjoint.norm_map T).trans_le hT) x
  · rw [adjoint_inner_left, hx, inner_self_eq_norm_sq]

/-- **Fixed vectors of a contraction.** For a contraction `T` of a Hilbert space, the orthogonal
complement of the range of `T - 1` is the space of vectors fixed by `T`. -/
theorem orthogonal_range_sub_one {T : E →L[𝕜] E} (hT : ‖T‖ ≤ 1) :
    (T - 1).rangeᗮ = T.eqLocus (1 : E →L[𝕜] E) := by
  have key (x : E) : x ∈ (T - 1).rangeᗮ ↔ adjoint T x = x := by
    rw [orthogonal_range, LinearMap.mem_ker]
    simp [sub_eq_zero]
  ext x
  rw [key, LinearMap.mem_eqLocus, coe_coe, coe_coe, one_apply_eq_self]
  refine ⟨fun h ↦ ?_, adjoint_apply_eq_self_of_apply_eq_self hT⟩
  simpa using adjoint_apply_eq_self_of_apply_eq_self ((adjoint.norm_map T).trans_le hT) h

end ContinuousLinearMap
