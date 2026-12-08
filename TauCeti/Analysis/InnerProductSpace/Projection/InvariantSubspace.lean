/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Matrices in a basis adapted to an invariant subspace

An orthonormal basis of an invariant subspace together with an orthonormal basis of its
orthogonal complement puts the operator in block upper triangular form. The diagonal blocks
represent its restriction and its compression, respectively.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace LinearMap

/-- In orthonormal bases of an invariant subspace and its orthogonal complement, an operator is
block upper triangular, with diagonal blocks given by the restriction and the compression. -/
theorem toMatrix_prod_map_orthogonalDecomposition {𝕜 E ι κ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (T : E →ₗ[𝕜] E) {V : Submodule 𝕜 E}
    [V.HasOrthogonalProjection]
    (hV : ∀ x ∈ V, T x ∈ V) (b : OrthonormalBasis ι 𝕜 V)
    (c : OrthonormalBasis κ 𝕜 Vᗮ) :
    let d := (b.prod c).map V.orthogonalDecomposition.symm
    T.toMatrix d.toBasis d.toBasis =
      fromBlocks ((T.restrict hV).toMatrix b.toBasis b.toBasis)
        ((V.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ Vᗮ.subtype).toMatrix
          c.toBasis b.toBasis) 0
        ((Vᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ Vᗮ.subtype).toMatrix
          c.toBasis c.toBasis) := by
  intro d
  have hdL (i : ι) : d (.inl i) = (b i : E) := by
    simp [d]
  have hdR (j : κ) : d (.inr j) = (c j : E) := by
    simp [d]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply, hdL,
      Submodule.coe_inner, LinearMap.restrict_apply]
  · simp only [fromBlocks_apply₁₂, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, hdL, hdR,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.subtype_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  · simpa [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply, hdL, hdR] using
      Submodule.inner_left_of_mem_orthogonal (hV _ (b j).property) (c i).property
  · simp only [fromBlocks_apply₂₂, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, hdR,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.subtype_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

end LinearMap
