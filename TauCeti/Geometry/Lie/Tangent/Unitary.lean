/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differentials of unitary and orthogonal representations

Let `φ : G → R` be a homomorphism from a Lie group to a normed algebra, and `L` a continuous linear
map of `R` with `L(φ g) = φ(g⁻¹)`. Then the differential of `φ` at the identity satisfies
`L(dφ X) = -dφ X` (`MonoidHom.map_mvfderiv_one_eq_neg`), because the differential of the inversion
is `-1`. For the conjugate transpose and the transpose of matrices this says that the differential
of a representation by unitary matrices has skew-Hermitian values
(`MonoidHom.conjTranspose_mvfderiv_one`), and that of a representation by orthogonal matrices has
skew-symmetric values (`MonoidHom.transpose_mvfderiv_one`).

No differentiability is assumed: the differential of a map that is not differentiable at the
identity is zero.
-/

public section

open scoped Manifold ContDiff Matrix Matrix.Norms.Operator

-- Use the operator-norm matrix topology for the differential of a matrix representation.
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace MonoidHom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 1 G]

/-- If a continuous linear map `L` satisfies `L(φ g) = φ(g⁻¹)` for a homomorphism `φ` into a normed
algebra, then `L(dφ X) = -dφ X` for the differential of `φ` at the identity. -/
theorem map_mvfderiv_one_eq_neg {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] (φ : G →* R)
    (L : R →L[𝕜] R) (hL : ∀ g, L (φ g) = φ g⁻¹) (X : GroupLieAlgebra I G) :
    L (mvfderiv I φ 1 X) = -mvfderiv I φ 1 X := by
  by_cases hφ : MDifferentiableAt I 𝓘(𝕜, R) φ 1
  swap
  · simp only [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hφ, ContinuousLinearMap.comp_zero,
      zero_apply, map_zero, neg_zero]
  have hfun : (L ∘ φ : G → R) = φ ∘ fun g : G ↦ g⁻¹ := funext hL
  rw [← L.mvfderiv_comp_apply hφ, hfun, mvfderiv_comp_apply_of_eq 1 hφ
    ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero) inv_one,
    GroupLieAlgebra.mfderiv_inv_one_apply, map_neg]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The differential at the identity of a representation by orthogonal matrices has skew-symmetric
values. -/
theorem transpose_mvfderiv_one {K : Type*} [NormedCommRing K] [NormedAlgebra 𝕜 K]
    (ρ : G →* Matrix n n K) (hρ : ∀ g, ρ g ∈ Matrix.orthogonalGroup n K)
    (X : GroupLieAlgebra I G) :
    (mvfderiv I ρ 1 X)ᵀ = -mvfderiv I ρ 1 X := by
  let L : Matrix n n K →L[𝕜] Matrix n n K :=
    ⟨(Matrix.transposeLinearEquiv n n 𝕜 K).toLinearMap, continuous_id.matrix_transpose⟩
  refine ρ.map_mvfderiv_one_eq_neg L (fun g ↦ ?_) X
  have h : (ρ g)ᵀ * ρ g = 1 := (Matrix.mem_orthogonalGroup_iff' n K).1 (hρ g)
  calc (ρ g)ᵀ = (ρ g)ᵀ * (ρ g * ρ g⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = ρ g⁻¹ := by rw [← mul_assoc, h, one_mul]

/-- The differential at the identity of a representation of a real Lie group by unitary matrices has
skew-Hermitian values. -/
theorem conjTranspose_mvfderiv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I 1 G] {K : Type*} [RCLike K]
    (ρ : G →* Matrix n n K) (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup n K)
    (X : GroupLieAlgebra I G) :
    (mvfderiv I ρ 1 X)ᴴ = -mvfderiv I ρ 1 X := by
  let L : Matrix n n K →L[ℝ] Matrix n n K :=
    ⟨(Matrix.conjTransposeLinearEquiv n n ℝ K).toLinearMap, continuous_id.matrix_conjTranspose⟩
  refine ρ.map_mvfderiv_one_eq_neg L (fun g ↦ ?_) X
  have h : (ρ g)ᴴ * ρ g = 1 := Matrix.mem_unitaryGroup_iff'.1 (hρ g)
  calc (ρ g)ᴴ = (ρ g)ᴴ * (ρ g * ρ g⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = ρ g⁻¹ := by rw [← mul_assoc, h, one_mul]

end MonoidHom
