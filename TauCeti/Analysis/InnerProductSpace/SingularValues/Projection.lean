/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic

/-!
# The part of a linear map captured by a subspace

Let `A : E →ₗ[𝕜] F` be a linear map between finite-dimensional inner product spaces and let `W` be
a subspace of `F` of dimension `k`. For every orthonormal basis `b` of `E`, the squared norms of
the orthogonal projections of the vectors `A (b i)` to `W` add up to at most `σ₀² + ⋯ + σₖ₋₁²`, the
sum of the `k` largest squared singular values of `A`
(`LinearMap.sum_sq_norm_starProjection_apply_le`). In the language of principal component
analysis, no `k`-dimensional subspace captures more of the total squared length of the vectors
`A (b i)` than the `k` leading singular directions do.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Section 7.4.
-/

public section

open Module Finset

namespace LinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The squared norms of the projections to a subspace `W` of the images under `A` of an
orthonormal basis add up to at most the sum of the `dim W` largest squared singular values
of `A`. -/
theorem sum_sq_norm_starProjection_apply_le (A : E →ₗ[𝕜] F) (b : OrthonormalBasis ι 𝕜 E)
    (W : Submodule 𝕜 F) :
    ∑ i, ‖W.starProjection (A (b i))‖ ^ 2 ≤
      ∑ j ∈ Finset.range (finrank 𝕜 W), A.singularValues j ^ 2 := by
  let P : E →ₗ[𝕜] F := W.starProjection.toLinearMap ∘ₗ A
  -- `P` has rank at most `dim W`, so its later singular values vanish.
  have hrank : finrank 𝕜 P.range ≤ finrank 𝕜 W := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, rfl⟩
    exact W.starProjection_apply_mem (A x)
  have hsum : ∑ i, ‖W.starProjection (A (b i))‖ ^ 2 = P.singularValues.sum fun _ s ↦ s ^ 2 :=
    RCLike.ofReal_injective (K := 𝕜) <|
      (P.trace_adjoint_comp_self_eq_sum_norm_apply_sq b).symm.trans
        P.trace_adjoint_comp_self_eq_sum_sq_singularValues
  rw [hsum, Finsupp.sum_of_support_subset (s := Finset.range (finrank 𝕜 W))]
  · gcongr with j
    · exact P.singularValues_nonneg j
    · simpa using singularValues_comp_le W.starProjection.toLinearMap A (c := 1)
        (fun y ↦ by simpa using W.norm_starProjection_apply_le y) j
  · intro j hj
    rw [Finsupp.mem_support_iff, singularValues_ne_zero_iff_lt_finrank_range] at hj
    exact Finset.mem_range.mpr (hj.trans_le hrank)
  · simp

end LinearMap
