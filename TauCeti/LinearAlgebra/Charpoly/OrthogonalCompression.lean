/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Compression
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Invariant subspaces and compression to the orthogonal complement

Let `T` be an endomorphism of a finite-dimensional inner product space preserving a subspace `W`.
The orthogonal complement `Wᗮ` need not be invariant, but the compression of `T` to it, that is `T`
followed by the orthogonal projection onto `Wᗮ`, is a model of the endomorphism induced by `T` on
the quotient by `W`. The characteristic polynomial of `T` is therefore the product of those of its
restriction to `W` and of its compression to `Wᗮ`. In matrix terms, orthonormal bases of `W` and
`Wᗮ` together form an orthonormal basis of the whole space in which `T` is block triangular, with
diagonal blocks the matrices of the restriction and of the compression. This is what an orthogonal
deflation of an eigenvalue problem rests on.

## Main results

* `LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_orthogonalCompression`: the characteristic
  polynomial of `T` is the product of those of `T` on `W` and of the compression of `T` to `Wᗮ`.
* `LinearMap.exists_orthonormalBasis_toMatrix_of_invariant`: orthonormal bases of `W` and `Wᗮ` glue
  to one in which the matrix of `T` is block triangular, with these two operators on the diagonal.
-/

public section

namespace LinearMap

/-- If `T` preserves `W`, its characteristic polynomial is the product of those of the restriction
of `T` to `W` and of the compression of `T` to the orthogonal complement of `W`. -/
theorem charpoly_eq_charpoly_restrict_mul_charpoly_orthogonalCompression {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E)
    {W : Submodule 𝕜 E} (hW : ∀ x ∈ W, T x ∈ W) :
    T.charpoly = (T.restrict hW).charpoly * (Wᗮ.orthogonalCompression T).charpoly := by
  refine charpoly_eq_mul_of_exact (i := W.subtype) (π := Wᗮ.orthogonalProjectionOnto.toLinearMap)
    W.injective_subtype (fun x ↦ ⟨x, by simp⟩) (fun x ↦ ?_) rfl (ext fun x ↦ ?_)
  · simp [Submodule.orthogonalProjectionOnto_eq_zero_iff]
  · -- `x` and its projection onto `Wᗮ` differ by a vector of `W`, which `T` sends into `W`
    have hx : x - Wᗮ.orthogonalProjectionOnto x ∈ W := by
      have h := Wᗮ.sub_starProjection_mem_orthogonal x
      rwa [Submodule.orthogonal_orthogonal, Submodule.starProjection_apply] at h
    have h0 : Wᗮ.orthogonalProjectionOnto (T (x - Wᗮ.orthogonalProjectionOnto x)) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact hW _ hx
    rw [map_sub, map_sub, sub_eq_zero] at h0
    simpa only [coe_comp, Function.comp_apply, Submodule.orthogonalCompression_apply,
      ContinuousLinearMap.coe_coe] using h0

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
