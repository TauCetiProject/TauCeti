/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Compression
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Orthonormal bases adapted to an invariant subspace

Let `T` be an endomorphism of a finite-dimensional inner product space preserving a subspace `W`.
Orthonormal bases of `W` and `Wᗮ` together form an orthonormal basis of the whole space in which
`T` is block triangular. The diagonal blocks are the matrices of the restriction of `T` to `W` and
of the compression of `T` to `Wᗮ`, that is `T` followed by the orthogonal projection onto `Wᗮ`.
This is what an orthogonal deflation of an eigenvalue problem rests on.

## Main results

* `LinearMap.exists_orthonormalBasis_toMatrix_of_invariant`: orthonormal bases of `W` and `Wᗮ` glue
  to one in which the matrix of `T` is block triangular, with these two operators on the diagonal.
-/

public section

namespace LinearMap

/-- Orthonormal bases of an invariant subspace `W` and of `Wᗮ`, indexed by the two halves of `ι`,
glue to an orthonormal basis in which the matrix of `T` is block triangular, with diagonal blocks
the matrices of the restriction of `T` to `W` and of the compression of `T` to `Wᗮ`. -/
theorem exists_orthonormalBasis_toMatrix_of_invariant {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    [DecidableEq ι] (T : E →ₗ[𝕜] E) {W : Submodule 𝕜 E} (hW : ∀ x ∈ W, T x ∈ W)
    (q : ι → Prop) [DecidablePred q]
    (e₁ : OrthonormalBasis {i // q i} 𝕜 W) (e₂ : OrthonormalBasis {i // ¬ q i} 𝕜 Wᗮ) :
    ∃ e : OrthonormalBasis ι 𝕜 E,
      (∀ i j : {i // q i}, toMatrix e.toBasis e.toBasis T i j =
        toMatrix e₁.toBasis e₁.toBasis (T.restrict hW) i j) ∧
      (∀ (i : {i // ¬ q i}) (j : {i // q i}), toMatrix e.toBasis e.toBasis T i j = 0) ∧
      ∀ i j : {i // ¬ q i}, toMatrix e.toBasis e.toBasis T i j =
        toMatrix e₂.toBasis e₂.toBasis (Wᗮ.orthogonalCompression T) i j := by
  let e : OrthonormalBasis ι 𝕜 E :=
    ((e₁.prod e₂).map W.orthogonalDecomposition.symm).reindex (Equiv.sumCompl q)
  have h₁ (i : {i // q i}) : e i = e₁ i := by simp [e]
  have h₂ (i : {i // ¬ q i}) : e i = e₂ i := by simp [e]
  refine ⟨e, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp [toMatrix_orthonormalBasis_apply, h₁]
  · rw [toMatrix_orthonormalBasis_apply, h₁, h₂]
    exact Submodule.inner_left_of_mem_orthogonal (hW _ (e₁ j).property) (e₂ i).property
  · simp only [toMatrix_orthonormalBasis_apply, h₂, Submodule.inner_orthogonalCompression_apply]

end LinearMap
