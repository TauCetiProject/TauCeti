/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.InnerProductSpace.Gram.Distance

/-!
# The dual metric in a basis

Let `b` be a finite basis of a finite-dimensional inner product space `E` over `𝕜` (`ℝ` or `ℂ`),
with Gram matrix `G = (⟪b i, b j⟫)` (`Matrix.gram 𝕜 b`). The coordinate functionals `b.coord j`
form the dual basis of the algebraic dual. Their Riesz representatives are the columns of the
inverse Gram matrix, `(b.coord j)♯ = ∑ k, (G⁻¹)ₖⱼ b k`
(`InnerProductSpace.toDual_symm_coord`), the biorthogonal vectors of
`LinearIndependent.sum_smul_gram_inv_inner`. Hence the Hermitian dual metric
`InnerProductSpace.dualMetric` has the inverse Gram matrix as its matrix in the dual basis,
`h*(b.coord j, b.coord k) = (G⁻¹)ₖⱼ` (`InnerProductSpace.dualMetric_coord`), conjugate-linear in
the first slot as `h*` is.

For a holomorphic chart of a Hermitian manifold, with `b` the coordinate vector fields
`∂/∂zₖ` at a point, viewed as vectors of the complex tangent space `E`, and `G = H` the matrix of
the Hermitian metric, these are the formulas `(dzⱼ)^♯_{h*} = ∑ₖ (H⁻¹)ₖⱼ ∂/∂zₖ` for the Riesz
representative in `E` and `h*(dzⱼ, dzₖ) = (H⁻¹)ₖⱼ`. The Riesz representative differs by a factor
`2` from the Gram dual `dzⱼ♯ = 2 ∑ₖ (H⁻¹)ₖⱼ ∂/∂zₖ` in the complexified tangent space, with
`∂/∂zₖ` the `(1,0)`-part of `bₖ`
(`TauCeti.tmulConj_baseChange_oneEquiv_complexAlternatingFormEquiv_symm_coord`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι] [DecidableEq ι]

local instance : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E

/-- **The Riesz representative of a coordinate functional** is a column of the inverse Gram
matrix: `(b.coord j)♯ = ∑ k, (G⁻¹)ₖⱼ b k` for the Gram matrix `G` of the basis `b`. -/
theorem toDual_symm_coord (b : Module.Basis ι 𝕜 E) (j : ι) :
    (toDual 𝕜 E).symm (LinearMap.toContinuousLinearMap (b.coord j)) =
      ∑ k, (gram 𝕜 b)⁻¹ k j • b k := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine ContinuousLinearMap.coe_injective (b.ext fun m ↦ ?_)
  simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, b.repr_self,
    Finsupp.single_apply, ContinuousLinearMap.coe_coe, toDual_apply_apply,
    b.linearIndependent.sum_smul_gram_inv_inner]
  exact if_congr eq_comm rfl rfl

/-- **The dual metric in the dual basis is the inverse Gram matrix**:
`h*(b.coord j, b.coord k) = (G⁻¹)ₖⱼ` for the Gram matrix `G` of the basis `b`. -/
@[simp]
theorem dualMetric_coord (b : Module.Basis ι 𝕜 E) (j k : ι) :
    dualMetric 𝕜 E (b.coord j) (b.coord k) = (gram 𝕜 b)⁻¹ k j := by
  rw [dualMetric_apply, toDual_symm_coord, toDual_symm_coord, inner_sum]
  simp [inner_smul_right, b.linearIndependent.sum_smul_gram_inv_inner]

end InnerProductSpace
