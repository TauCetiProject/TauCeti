/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Subspaces of `ℓ¹` of finite codimension

Let `M` be a subspace of `ℓ¹(ι, 𝕜)` of finite codimension, for an infinite index type `ι` and a
locally compact field `𝕜`. Then `M` contains vectors of `ℓ¹` norm close to `2` with a coordinate of
norm close to `1`. So the inclusion of `M`, with the `ℓ¹` norm, into `ℓ∞` has norm at least `1 / 2`,
however large the codimension is.

For the proof, the images of the coordinate vectors `eₖ` in the finite-dimensional quotient of `ℓ¹`
by the closure of `M` are bounded, so two of them, those of `eₖ` and `eₗ`, are as close as we like.
Correcting `eₖ - eₗ` by a small vector gives a vector of the closure, and a second small correction
gives a vector of `M`.

## Main results

* `lp.exists_mem_norm_le_two_add`: for every `ε > 0` there is `x ∈ M` with `‖x‖₁ ≤ 2 + ε` and
  `1 - ε ≤ ‖x k‖` for some `k`.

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
theorem exists_mem_norm_le_two_add (M : Submodule 𝕜 ℓ¹(ι, 𝕜)) [FiniteDimensional 𝕜 (ℓ¹(ι, 𝕜) ⧸ M)]
    {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ M, ‖x‖ ≤ 2 + ε ∧ ∃ k, 1 - ε ≤ ‖x k‖ := by
  classical
  let N := M.topologicalClosure
  have : IsClosed (N : Set ℓ¹(ι, 𝕜)) := M.isClosed_topologicalClosure
  have : FiniteDimensional 𝕜 (ℓ¹(ι, 𝕜) ⧸ N) :=
    .of_surjective _ (Submodule.factor_surjective M.le_topologicalClosure)
  have : ProperSpace (ℓ¹(ι, 𝕜) ⧸ N) := FiniteDimensional.proper 𝕜 _
  let e (k : ℕ) : ℓ¹(ι, 𝕜) := lp.single 1 (Infinite.natEmbedding ι k) 1
  have he (k : ℕ) : ‖e k‖ = 1 := by simp [e, lp.norm_single]
  -- Two of the coordinate vectors have images in the quotient at distance less than `ε / 2`.
  obtain ⟨_, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℓ¹(ι, 𝕜) ⧸ N) 1).tendsto_subseq
    (x := fun k ↦ Submodule.Quotient.mk (e k)) fun k ↦ by
      simpa using (Submodule.Quotient.norm_mk_le N (e k)).trans_eq (he k)
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq (ε / 2) (half_pos hε)
  have hdist := hn (n + 1) n.le_succ
  rw [dist_eq_norm, Function.comp_apply, Function.comp_apply, ← Submodule.Quotient.mk_sub] at hdist
  set k := φ (n + 1)
  set l := φ n
  have hkl : l ≠ k := (hφ n.lt_succ_self).ne
  -- Lift the difference of the images to a vector `y` of norm less than `ε / 2`.
  obtain ⟨y, hy, hyε⟩ := (QuotientAddGroup.norm_lt_iff (S := N.toAddSubgroup)).mp hdist
  have hmem : e k - e l - y ∈ N := (Submodule.Quotient.eq N).mp hy.symm
  -- Approximate `e k - e l - y`, which lies in the closure of `M`, by a vector `x` of `M`.
  obtain ⟨x, hxM, hx⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) (half_pos hε)
  obtain ⟨z, rfl⟩ : ∃ z, x = e k - e l - z := ⟨e k - e l - x, by abel⟩
  have hz : ‖z‖ ≤ ε := by
    rw [dist_eq_norm, sub_sub_sub_cancel_left] at hx
    linarith [norm_le_norm_add_norm_sub' z y]
  refine ⟨_, hxM, ?_, Infinite.natEmbedding ι k, ?_⟩
  · linarith [norm_sub_le (e k - e l) z, norm_sub_le (e k) (e l), he k, he l]
  · have hk : (e k - e l) (Infinite.natEmbedding ι k) = 1 := by
      simp [e, hkl.symm]
    have hzk := lp.norm_apply_le_norm one_ne_zero z (Infinite.natEmbedding ι k)
    rw [FunLike.coe_sub, Pi.sub_apply, hk]
    linarith [norm_sub_norm_le (1 : 𝕜) (z (Infinite.natEmbedding ι k)), norm_one (α := 𝕜)]

end lp
