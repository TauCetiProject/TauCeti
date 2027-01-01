/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Compact.Estimate

/-!
# Compact-error estimates on a closed subspace

Let `T` be a continuous linear map on a Banach space and `K` a compact operator. If the estimate
`‖x‖ ≤ C * (‖T x‖ + ‖K x‖)` holds for the vectors `x` of a closed subspace `M` on which `T` is
injective, then `T` is bounded below on `M`. In
`ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate` the estimate is assumed on the
whole space. Here it is only needed on `M`, as for an elliptic estimate that holds under a boundary
condition.

## Main statements

* `ContinuousLinearMap.exists_pos_mul_norm_le_of_forall_mem_compact_estimate`: the statement above.
* `ContinuousLinearMap.exists_pos_mul_norm_le_of_forall_map_mem_compact_estimate`: the case of the
  vectors `x` such that `N x` lies in a closed subspace, for a continuous linear map `N`, such as a
  boundary operator.

## References

* J. Peetre, *Another approach to elliptic boundary problems*, Comm. Pure Appl. Math. 14 (1961),
  711–731.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G] {C : ℝ}

/-- If `‖x‖ ≤ C * (‖T x‖ + ‖K x‖)` for every `x` in a closed subspace `M`, with `K` compact, and
the kernel of `T` meets `M` only in zero, then `T` is bounded below on `M`. -/
theorem exists_pos_mul_norm_le_of_forall_mem_compact_estimate (T : E →L[𝕜] F) {K : E →L[𝕜] G}
    (hK : IsCompactOperator K) {M : Submodule 𝕜 E} (hM : IsClosed (M : Set E))
    (hbound : ∀ x ∈ M, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖)) (hdisj : Disjoint T.ker M) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ M, c * ‖x‖ ≤ ‖T x‖ := by
  have := hM.completeSpace_coe
  have hK' : IsCompactOperator (K.comp M.subtypeL) := by
    simpa only [coe_comp] using hK.comp_clm M.subtypeL
  obtain ⟨C', S, hS, hS'⟩ := exists_compact_estimate_of_norm_le_mul_add_norm
    (T := T.comp M.subtypeL) hK' fun x ↦ hbound x x.property
  obtain ⟨c, hc, hcx⟩ := exists_pos_mul_norm_le_of_compact_estimate (M := ⊤)
    (T.comp M.subtypeL) hS hS' isClosed_univ (by
      rw [disjoint_top, Submodule.eq_bot_iff]
      exact fun x hx ↦ Subtype.ext (Submodule.disjoint_def.1 hdisj x hx x.property))
  exact ⟨c, hc, fun x hx ↦ hcx ⟨x, hx⟩ Submodule.mem_top⟩

/-- Let `N` be a continuous linear map and `Z` a closed subspace of its target. If
`‖x‖ ≤ C * (‖T x‖ + ‖K x‖)` whenever `N x ∈ Z`, with `K` compact, and `T x = 0` and `N x ∈ Z` only
for `x = 0`, then `T` is bounded below on the vectors `x` with `N x ∈ Z`. -/
theorem exists_pos_mul_norm_le_of_forall_map_mem_compact_estimate {H : Type*}
    [SeminormedAddCommGroup H] [NormedSpace 𝕜 H] (T : E →L[𝕜] F) {K : E →L[𝕜] G}
    (hK : IsCompactOperator K) (N : E →L[𝕜] H) {Z : Submodule 𝕜 H} (hZ : IsClosed (Z : Set H))
    (hbound : ∀ x, N x ∈ Z → ‖x‖ ≤ C * (‖T x‖ + ‖K x‖)) (hinj : ∀ x, T x = 0 → N x ∈ Z → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, N x ∈ Z → c * ‖x‖ ≤ ‖T x‖ :=
  T.exists_pos_mul_norm_le_of_forall_mem_compact_estimate (M := Z.comap N.toLinearMap) hK
    (hZ.preimage N.continuous) hbound
    (Submodule.disjoint_def.2 fun x hT hN ↦ hinj x (LinearMap.mem_ker.1 hT) hN)

end ContinuousLinearMap
