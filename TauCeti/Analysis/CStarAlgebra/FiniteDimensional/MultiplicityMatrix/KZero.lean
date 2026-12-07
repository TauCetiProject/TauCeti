/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.FiniteDimensional.KZero
public import TauCeti.Analysis.CStarAlgebra.FiniteDimensional.MultiplicityMatrix.Basic

/-!
# The `K₀`-map of a multiplicity matrix

Let `φ : ∀ i, CStarMatrix (n i) (n i) ℂ →⋆ₙₐ[ℂ] ∀ j, CStarMatrix (m j) (m j) ℂ` be a
`⋆`-homomorphism between finite direct sums of full complex matrix algebras with nonempty blocks.
In the minimal-projection coordinates `K₀ ≃+ ℤ^ι` and `K₀ ≃+ ℤ^κ` of
`TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv`, the homomorphism `K₀(φ)` is multiplication by
the multiplicity matrix of `φ`: a minimal projection of the `i`-th source summand is sent to a
projection of rank `φ.multiplicityMatrix j i` in the `j`-th target summand. This is compatible with
composition, where multiplicity matrices multiply (`NonUnitalStarAlgHom.multiplicityMatrix_comp`).

## Main statements

* `NonUnitalStarAlgHom.cstarMatrixPiRankEquiv_map`: `K₀(φ)` in minimal-projection coordinates is
  `x ↦ φ.multiplicityMatrix *ᵥ x`.

## References

* M. Rørdam, *Classification of Nuclear C⋆-Algebras*, Encyclopaedia of Mathematical Sciences 126,
  Springer (2002), Section 1.1.
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  Section 7.2.
-/

public section

open Matrix Algebra TauCeti

namespace NonUnitalStarAlgHom

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ι → Type*}
  {m : κ → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
  [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] [∀ j, Nonempty (m j)]

/-- **The `K₀`-map of a `⋆`-homomorphism of matrix direct sums is its multiplicity matrix.** In the
minimal-projection coordinates of `TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv`, the
homomorphism `K₀(φ)` induced by
`φ : ∀ i, CStarMatrix (n i) (n i) ℂ →⋆ₙₐ[ℂ] ∀ j, CStarMatrix (m j) (m j) ℂ` is multiplication by
`φ.multiplicityMatrix`. -/
@[simp]
theorem cstarMatrixPiRankEquiv_map
    (φ : (∀ i, CStarMatrix (n i) (n i) ℂ) →⋆ₙₐ[ℂ] (∀ j, CStarMatrix (m j) (m j) ℂ))
    (x : ProjectionKZero (∀ i, CStarMatrix (n i) (n i) ℂ)) :
    ProjectionKZero.cstarMatrixPiRankEquiv m
        (ProjectionKZero.map (NonUnitalStarRingHom.ofClass φ) x) =
      φ.multiplicityMatrix.map ((↑) : ℕ → ℤ) *ᵥ ProjectionKZero.cstarMatrixPiRankEquiv n x := by
  -- Both sides are additive in the coordinates of `x`, so it suffices to compare them on the
  -- coordinates `Pi.single i 1` of a minimal projection of each source summand.
  have key : (ProjectionKZero.cstarMatrixPiRankEquiv m).toAddMonoidHom.comp
      ((ProjectionKZero.map (NonUnitalStarRingHom.ofClass φ)).comp
        (ProjectionKZero.cstarMatrixPiRankEquiv n).symm.toAddMonoidHom) =
      (φ.multiplicityMatrix.map ((↑) : ℕ → ℤ)).mulVecLin.toAddMonoidHom := by
    refine AddMonoidHom.functions_ext _ _ _ fun i z ↦ ?_
    -- Both sides are `ℤ`-linear, so it suffices to compare them on `Pi.single i 1`.
    rw [← mul_one z, ← smul_eq_mul, Pi.single_smul', map_zsmul, map_zsmul]
    congr 1
    -- `Pi.single i 1` is the class of a minimal projection, which `φ` sends to a projection whose
    -- `j`-th block has rank `φ.multiplicityMatrix j i`.
    have hx := ProjectionKZero.cstarMatrixPiRankEquiv_symm_single i (Classical.arbitrary (n i))
    ext j
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe,
      mulVecLin_apply, mulVec_single_one, col_apply, Matrix.map_apply, hx]
    rw [ProjectionKZero.map_of_mk, ProjectionKZero.cstarMatrixPiRankEquiv_of_mk_fin_one,
      φ.multiplicityMatrix_apply_eq_rank_single j i (Classical.arbitrary (n i))]
    simp
  simpa using DFunLike.congr_fun key (ProjectionKZero.cstarMatrixPiRankEquiv n x)

end NonUnitalStarAlgHom
