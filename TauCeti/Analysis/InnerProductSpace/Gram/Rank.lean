/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The kernel and the rank of a Gram matrix

For a finite family `v` of vectors of an inner product space, the Gram matrix `Matrix.gram 𝕜 v`
kills a coefficient vector `c` exactly when the combination `∑ i, c i • v i` vanishes
(`Matrix.gram_mulVec_eq_zero_iff`): one direction is the identity
`star c ⬝ᵥ gram 𝕜 v *ᵥ c = ⟪∑ i, c i • v i, ∑ i, c i • v i⟫`, the other reads the entries of
`gram 𝕜 v *ᵥ c` as the inner products `⟪v i, ∑ j, c j • v j⟫`. So the kernel of the Gram matrix
is the kernel of `Fintype.linearCombination 𝕜 v` (`Matrix.ker_mulVecLin_gram`), and by
rank–nullity the rank of the Gram matrix is the dimension of the span of the family
(`Matrix.rank_gram`), while its kernel has dimension the number of vectors minus that dimension
(`Matrix.finrank_ker_mulVecLin_gram`).

The second description of the entries needs no definiteness: over a seminormed inner product
space the Gram matrix still factors through `Fintype.linearCombination 𝕜 v`, so its rank is at
most the dimension of the span of the family (`Matrix.rank_gram_le`).

For equiangular lines, where the Gram matrix is `I + α S` for a Seidel matrix `S`, the kernel
dimension is the multiplicity of the Seidel eigenvalue `-1/α`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, §10.6.1.
-/

public section

open Module

open scoped InnerProductSpace

namespace Matrix

variable {𝕜 E n : Type*} [RCLike 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The rank of the Gram matrix of a finite family of vectors is at most the dimension of their
span. This needs no definiteness of the inner product; over a normed space it is an equality,
`Matrix.rank_gram`. -/
theorem rank_gram_le [Finite n] (v : n → E) :
    (gram 𝕜 v).rank ≤ finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
  have := Fintype.ofFinite n
  have h : (gram 𝕜 v).mulVecLin =
      (LinearMap.pi fun i => innerₛₗ 𝕜 (v i)) ∘ₗ Fintype.linearCombination 𝕜 v := by
    refine LinearMap.ext fun c => funext fun i => ?_
    simp [mulVec, dotProduct, Fintype.linearCombination_apply, mul_comm]
  rw [← finrank_range_mulVecLin, h, LinearMap.range_comp, ← Fintype.range_linearCombination]
  exact Submodule.finrank_map_le _ _

end Seminormed

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype n]

/-- The Gram matrix of a family `v` kills the coefficient vector `c` exactly when the linear
combination `∑ i, c i • v i` vanishes. -/
theorem gram_mulVec_eq_zero_iff {v : n → E} {c : n → 𝕜} :
    gram 𝕜 v *ᵥ c = 0 ↔ ∑ i, c i • v i = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hc := star_dotProduct_gram_mulVec v c c
    rwa [h, dotProduct_zero, eq_comm, inner_self_eq_zero] at hc
  · ext i
    simp [mulVec, dotProduct, mul_comm _ (c _), ← inner_smul_right, ← inner_sum, h]

/-- The kernel of the Gram matrix of a finite family `v` is the kernel of the linear combination
map `c ↦ ∑ i, c i • v i`. -/
theorem ker_mulVecLin_gram (v : n → E) :
    LinearMap.ker (gram 𝕜 v).mulVecLin = LinearMap.ker (Fintype.linearCombination 𝕜 v) := by
  ext c
  simp [gram_mulVec_eq_zero_iff, Fintype.linearCombination_apply]

/-- The kernel of the Gram matrix of a family of `n` vectors has dimension `n` minus the
dimension of the span of the family. -/
theorem finrank_ker_mulVecLin_gram (v : n → E) :
    finrank 𝕜 (LinearMap.ker (gram 𝕜 v).mulVecLin) =
      Fintype.card n - finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
  have h := (Fintype.linearCombination 𝕜 v).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, finrank_fintype_fun_eq_card] at h
  rw [ker_mulVecLin_gram]
  omega

omit [Fintype n] in
/-- The rank of the Gram matrix of a family of vectors is the dimension of their span. -/
theorem rank_gram [Finite n] (v : n → E) :
    (gram 𝕜 v).rank = finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
  have := Fintype.ofFinite n
  have h := (gram 𝕜 v).mulVecLin.finrank_range_add_finrank_ker
  have h' := (Fintype.linearCombination 𝕜 v).finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, ker_mulVecLin_gram] at h
  rw [Fintype.range_linearCombination] at h'
  omega

end Matrix
