/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation

/-!
# Vectors equal to their expansion along an orthonormal family

For an orthonormal family `v` in an inner product space, a vector `x` is the sum of its expansion
`∑ᵢ ⟪vᵢ, x⟫ vᵢ` exactly when Bessel's inequality `∑ᵢ ‖⟪vᵢ, x⟫‖² ≤ ‖x‖²` is an equality, and
exactly when `x` lies in the closed span of `v`. The space need not be complete, and its seminorm
need not be a norm. For a Hilbert basis every vector is of this kind, and Mathlib's
`HilbertBasis.hasSum_repr` is the corresponding statement; the versions here apply to orthonormal
families that are not total, for instance to a basis of a closed subspace.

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

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {v : ι → E} {x : E}

/-- **Equality in Bessel's inequality.** A vector `x` is the sum of its expansion `∑ᵢ ⟪vᵢ, x⟫ vᵢ`
along an orthonormal family `v` exactly when `∑ᵢ ‖⟪vᵢ, x⟫‖² = ‖x‖²`. -/
theorem hasSum_inner_smul_iff_hasSum_norm_sq (hv : Orthonormal 𝕜 v) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) x ↔ HasSum (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [norm_smul, hv.norm_eq_one] using
      TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := 𝕜)
        (fun i j hij ↦ by simp [inner_smul_left, inner_smul_right, hv.inner_eq_zero hij]) h
  · rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [← norm_sub_rev x]
    have h1 := (Tendsto.const_sub (‖x‖ ^ 2) h).sqrt
    rw [sub_self, Real.sqrt_zero] at h1
    exact h1.congr fun s ↦ by
      rw [← hv.norm_sub_sum_inner_smul_sq, Real.sqrt_sq (norm_nonneg _)]

/-- A vector `x` is the sum of its expansion `∑ᵢ ⟪vᵢ, x⟫ vᵢ` along an orthonormal family `v` exactly
when it lies in the closed span of `v`. -/
theorem hasSum_inner_smul_iff_mem_topologicalClosure (hv : Orthonormal 𝕜 v) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) x ↔
      x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  refine ⟨fun h ↦ h.mem (Submodule.isClosed_topologicalClosure _) fun i ↦
    Submodule.le_topologicalClosure _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)),
    hv.hasSum_inner_smul_of_mem_topologicalClosure⟩

end Orthonormal
