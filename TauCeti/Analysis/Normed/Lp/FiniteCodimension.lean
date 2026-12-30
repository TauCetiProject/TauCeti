/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Subspaces of `ℓ¹` of finite codimension

Let `M` be a subspace of `ℓ¹(ι, 𝕜)` of finite codimension, for an infinite index type `ι` and a
locally compact nontrivially normed field `𝕜`. Then `M` contains, for every `ε > 0`, a vector of
`ℓ¹` norm at most `2 + ε` with a coordinate of norm at least `1 - ε`. So the inclusion of `M`, with
the `ℓ¹` norm, into `ℓ∞` has norm at least `1 / 2`, however large the codimension is.

For the proof, the images of the coordinate vectors `eₖ` in the finite-dimensional quotient of `ℓ¹`
by the closure of `M` are bounded, so two of them, those of `eₖ` and `eₗ`, are as close as we like.
The norm of the image of `eₖ - eₗ` is its distance to the closure of `M`, which is its distance to
`M`, so a small correction of `eₖ - eₗ` lies in `M`.

## Main results

* `lp.exists_mem_norm_le_two_add_and_one_sub_le_norm_apply`: for every `ε > 0` there is
  `x ∈ M` with `‖x‖₁ ≤ 2 + ε` and `1 - ε ≤ ‖x k‖` for some `k`.

## References

* M. Ullrich, *On bounds between all s-numbers and widths of convex sets*, arXiv:2608.05024
  (2026).
-/

public section

open scoped ENNReal lp

namespace lp

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜] [Infinite ι]

/-- A subspace `M` of `ℓ¹` of finite codimension contains, for every `ε > 0`, a vector whose
`ℓ¹` norm is at most `2 + ε` and one of whose coordinates has norm at least `1 - ε`. The subspace
need not be closed. -/
theorem exists_mem_norm_le_two_add_and_one_sub_le_norm_apply (M : Submodule 𝕜 ℓ¹(ι, 𝕜))
    [FiniteDimensional 𝕜 (ℓ¹(ι, 𝕜) ⧸ M)] {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ M, ‖x‖ ≤ 2 + ε ∧ ∃ k, 1 - ε ≤ ‖x k‖ := by
  classical
  let N := M.topologicalClosure
  have : IsClosed (N : Set ℓ¹(ι, 𝕜)) := M.isClosed_topologicalClosure
  have : FiniteDimensional 𝕜 (ℓ¹(ι, 𝕜) ⧸ N) :=
    .of_surjective _ (Submodule.factor_surjective M.le_topologicalClosure)
  have : ProperSpace (ℓ¹(ι, 𝕜) ⧸ N) := FiniteDimensional.proper 𝕜 _
  let e (k : ℕ) : ℓ¹(ι, 𝕜) := lp.single 1 (Infinite.natEmbedding ι k) 1
  have he (k : ℕ) : ‖e k‖ = 1 := by simp [e, lp.norm_single]
  -- Two of the coordinate vectors have images in the quotient at distance less than `ε`.
  obtain ⟨k, l, hkl, hdist⟩ := (isCompactOperator_of_locallyCompactSpace_dom
    N.mkQL).exists_dist_lt_of_norm_le (fun k ↦ (he k).le) hε
  -- So their difference is at distance less than `ε` from `N`, equivalently from `M`.
  rw [dist_eq_norm, ← map_sub, ContinuousLinearMap.coe_coe, Submodule.norm_mkQL_apply,
    Submodule.topologicalClosure_coe, Metric.infDist_closure,
    Metric.infDist_lt_iff ⟨0, M.zero_mem⟩] at hdist
  obtain ⟨x, hxM, hx⟩ := hdist
  obtain ⟨z, rfl⟩ : ∃ z, x = e k - e l - z := ⟨e k - e l - x, by abel⟩
  have hz : ‖z‖ ≤ ε := by simpa [dist_eq_norm] using hx.le
  refine ⟨_, hxM, ?_, Infinite.natEmbedding ι k, ?_⟩
  · linarith [norm_sub_le (e k - e l) z, norm_sub_le (e k) (e l), he k, he l]
  · have hk : (e k - e l) (Infinite.natEmbedding ι k) = 1 := by
      simp [e, hkl.ne]
    have hzk := lp.norm_apply_le_norm one_ne_zero z (Infinite.natEmbedding ι k)
    rw [FunLike.coe_sub, Pi.sub_apply, hk]
    linarith [norm_sub_norm_le (1 : 𝕜) (z (Infinite.natEmbedding ι k)), norm_one (α := 𝕜)]

end lp
