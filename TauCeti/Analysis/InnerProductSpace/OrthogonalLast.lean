/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The orthogonal complement of the last vector of an orthonormal basis

An orthonormal basis `b` indexed by `Fin (n + 1)` restricts to an orthonormal basis
`b.orthogonalLast`, indexed by `Fin n`, of the orthogonal complement of its last vector: its
`i`-th vector is `b i.castSucc`.  Unlike Mathlib's
`OrthonormalBasis.fromOrthogonalSpanSingleton`, which chooses some orthonormal basis of the
orthogonal complement of a nonzero vector, this basis is determined by `b`.

Iterating it peels the vectors of `b` off one at a time, last to first.  This is how a basis of a
Euclidean space determines compatible bases of the successive equators of its unit sphere, along
which the homology of spheres is computed by induction on the dimension.

Read on a linear isometry `φ : 𝕜ⁿ⁺¹ ≃ E`, an orthonormal frame of `E`, this is the linear isometry
`φ.orthogonalLast : 𝕜ⁿ ≃ (𝕜 ∙ φ eₙ)ᗮ`, `v ↦ φ (v, 0)`, onto the orthogonal complement of the image
of the last coordinate vector: the frame of a hypersurface induced by a frame whose last vector is
a unit normal.

## Main declarations

* `OrthonormalBasis.orthogonalLast`: the orthonormal basis of the orthogonal complement of the
  last vector of `b` given by its remaining vectors, with
  `OrthonormalBasis.coe_orthogonalLast_apply` computing its vectors.
* `LinearIsometryEquiv.orthogonalLast`: the linear isometry `v ↦ φ (v, 0)` from `𝕜ⁿ` onto the
  orthogonal complement of the image of the last coordinate vector under `φ : 𝕜ⁿ⁺¹ ≃ E`, with
  `LinearIsometryEquiv.coe_orthogonalLast_apply` computing it.
-/

public section

open Module

namespace OrthonormalBasis

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ}

/-- The orthonormal basis of the orthogonal complement of the last vector of an orthonormal basis
`b`, given by the remaining vectors of `b` in their order: its `i`-th vector is `b i.castSucc`
(`OrthonormalBasis.coe_orthogonalLast_apply`). -/
noncomputable def orthogonalLast (b : OrthonormalBasis (Fin (n + 1)) 𝕜 E) :
    OrthonormalBasis (Fin n) 𝕜 (𝕜 ∙ b (Fin.last n))ᗮ :=
  have hon : Orthonormal 𝕜 fun i : Fin n ↦
      (⟨b i.castSucc, Submodule.mem_orthogonal_singleton_iff_inner_right.2 <|
        b.inner_eq_zero (Fin.castSucc_ne_last i).symm⟩ : (𝕜 ∙ b (Fin.last n))ᗮ) :=
    orthonormal_iff_ite.2 fun i j ↦ by simp [orthonormal_iff_ite.1 b.orthonormal]
  have : Fact (finrank 𝕜 E = n + 1) := ⟨by simp [finrank_eq_card_basis b.toBasis]⟩
  have : FiniteDimensional 𝕜 E := b.toBasis.finiteDimensional_of_finite
  -- `n` orthonormal vectors span the `n`-dimensional orthogonal complement.
  OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin,
      Submodule.finrank_orthogonal_span_singleton (n := n) (b.orthonormal.ne_zero _)])).ge

/-- The `i`-th vector of `b.orthogonalLast` is `b i.castSucc`. -/
@[simp]
theorem coe_orthogonalLast_apply (b : OrthonormalBasis (Fin (n + 1)) 𝕜 E) (i : Fin n) :
    (b.orthogonalLast i : E) = b i.castSucc := by
  rw [orthogonalLast, OrthonormalBasis.coe_mk]

end OrthonormalBasis

namespace LinearIsometryEquiv

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ}

/-- **The frame of the orthogonal complement of the last frame vector.** For a linear isometry
`φ : 𝕜ⁿ⁺¹ ≃ E`, the linear isometry `v ↦ φ (v, 0)` from `𝕜ⁿ` onto the orthogonal complement of the
image `φ eₙ` of the last coordinate vector (`LinearIsometryEquiv.coe_orthogonalLast_apply`): the
inverse of the coordinates in the orthonormal basis
`OrthonormalBasis.orthogonalLast` of the basis `φ e₀, …, φ eₙ`. -/
noncomputable def orthogonalLast (φ : EuclideanSpace 𝕜 (Fin (n + 1)) ≃ₗᵢ[𝕜] E) :
    EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜] (𝕜 ∙ φ (EuclideanSpace.single (Fin.last n) 1))ᗮ :=
  ((EuclideanSpace.basisFun (Fin (n + 1)) 𝕜).map φ).orthogonalLast.repr.symm.trans
    (LinearIsometryEquiv.ofEq _ _ (by simp))

/-- `φ.orthogonalLast` sends `v ∈ 𝕜ⁿ` to `φ (v, 0)`. -/
@[simp]
theorem coe_orthogonalLast_apply (φ : EuclideanSpace 𝕜 (Fin (n + 1)) ≃ₗᵢ[𝕜] E)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    (φ.orthogonalLast v : E) = φ (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) 0)) := by
  have h : WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) 0 : Fin (n + 1) → 𝕜) =
      ∑ i : Fin n, v i • EuclideanSpace.single i.castSucc (1 : 𝕜) := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [Fin.castSucc_ne_last]
    · simp [Pi.single_apply, Fin.castSucc_inj]
  rw [h, map_sum, orthogonalLast, trans_apply, coe_ofEq_apply,
    ← OrthonormalBasis.sum_repr_symm, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.coe_smul, OrthonormalBasis.coe_orthogonalLast_apply, OrthonormalBasis.map_apply,
    EuclideanSpace.basisFun_apply, map_smul]

end LinearIsometryEquiv
