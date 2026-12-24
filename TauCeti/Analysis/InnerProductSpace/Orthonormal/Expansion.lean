/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# Vectors equal to their expansion along an orthonormal family

For an orthonormal family `v` in an inner product space, a vector `x` is the sum of its expansion
`∑ᵢ ⟪vᵢ, x⟫ vᵢ` exactly when Bessel's inequality `∑ᵢ ‖⟪vᵢ, x⟫‖² ≤ ‖x‖²` is an equality, and
exactly when `x` lies in the closed span of `v`. The space need not be complete. For a Hilbert
basis every vector is of this kind, and Mathlib's `HilbertBasis.hasSum_repr` is the corresponding
statement; the versions here apply to orthonormal families that are not total, for instance to a
basis of a closed subspace.

## Main results

* `Orthonormal.hasSum_inner_smul_iff_hasSum_norm_sq`: the expansion sums to `x` exactly when
  Bessel's inequality is an equality at `x`.
* `Orthonormal.hasSum_inner_smul_iff_mem_topologicalClosure`: the expansion sums to `x` exactly
  when `x` lies in the closed span.
-/

public section

open Filter
open scoped InnerProductSpace Topology

namespace Orthonormal

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {v : ι → E} {x : E}

/-- **Equality in Bessel's inequality.** A vector `x` is the sum of its expansion `∑ᵢ ⟪vᵢ, x⟫ vᵢ`
along an orthonormal family `v` exactly when `∑ᵢ ‖⟪vᵢ, x⟫‖² = ‖x‖²`. -/
theorem hasSum_inner_smul_iff_hasSum_norm_sq (hv : Orthonormal 𝕜 v) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) x ↔ HasSum (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  rw [HasSum, HasSum, tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← norm_sub_rev x]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := (h.pow 2).const_sub (‖x‖ ^ 2)
    simp_rw [hv.norm_sub_sum_inner_smul_sq] at h1
    refine (h1.congr fun s ↦ sub_sub_cancel _ _).trans_eq (by simp)
  · have h1 := (h.const_sub (‖x‖ ^ 2)).sqrt
    rw [sub_self, Real.sqrt_zero] at h1
    exact h1.congr fun s ↦ by
      rw [← hv.norm_sub_sum_inner_smul_sq, Real.sqrt_sq (norm_nonneg _)]

/-- A vector `x` is the sum of its expansion `∑ᵢ ⟪vᵢ, x⟫ vᵢ` along an orthonormal family `v` exactly
when it lies in the closed span of `v`. -/
theorem hasSum_inner_smul_iff_mem_topologicalClosure (hv : Orthonormal 𝕜 v) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) x ↔
      x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  refine ⟨fun h ↦ (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h <| .of_forall fun s ↦
    Submodule.le_topologicalClosure _ <| sum_mem fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun h ↦ ?_⟩
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 h ε hε
  obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  filter_upwards [eventually_ge_atTop l.support] with s hs
  set y := l.sum fun i c ↦ c • v i
  have hy : ∑ i ∈ s, ⟪v i, y⟫_𝕜 • v i = y := by
    refine .trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      (l.sum_of_support_subset hs (fun i c ↦ c • v i) (by simp)).symm
    rw [← hv.inner_right_finsupp l i, Finsupp.linearCombination_apply]
  -- The partial sums reproduce `y`, so the remainder of `x` is that of `x - y`.
  have hr : x - ∑ i ∈ s, ⟪v i, x⟫_𝕜 • v i =
      (x - y) - ∑ i ∈ s, ⟪v i, x - y⟫_𝕜 • v i := by
    simp_rw [inner_sub_right, sub_smul, Finset.sum_sub_distrib, hy]
    abel
  rw [dist_eq_norm] at hxy
  rw [dist_comm, dist_eq_norm, hr]
  refine lt_of_le_of_lt ?_ hxy
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [hv.norm_sub_sum_inner_smul_sq]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ by positivity)

end Orthonormal
