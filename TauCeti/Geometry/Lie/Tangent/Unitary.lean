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

Let `f : G → V` be a map from a Lie group to a normed space, and `L` a continuous linear map of `V`
with `L(f g) = f(g⁻¹)`. Then the differential of `f` at the identity satisfies `L(df X) = -df X`
(`TauCeti.Lie.map_mvfderiv_one_eq_neg`), because the differential of the inversion is `-1`. For the
star operation of a normed star algebra this says that the differential of a homomorphism to the
unitary elements has skew-adjoint values (`MonoidHom.star_mvfderiv_one`). In particular the
differential of a representation by unitary matrices has skew-Hermitian values
(`MonoidHom.conjTranspose_mvfderiv_one`). For the transpose of matrices it says that the
differential of a representation by orthogonal matrices has skew-symmetric values
(`MonoidHom.transpose_mvfderiv_one`).

No differentiability is assumed: the differential of a map that is not differentiable at the
identity is zero.
-/

public section

open scoped Manifold ContDiff Matrix Matrix.Norms.Operator

-- Use the operator-norm matrix topology for the differential of a matrix representation.
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 1 G]

/-- If a continuous linear map `L` satisfies `L(f g) = f(g⁻¹)` for a map `f` from a Lie group to a
normed space, then `L(df X) = -df X` for the differential of `f` at the identity. -/
theorem TauCeti.Lie.map_mvfderiv_one_eq_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (f : G → V) (L : V →L[𝕜] V) (hL : ∀ g, L (f g) = f g⁻¹) (X : GroupLieAlgebra I G) :
    L (mvfderiv I f 1 X) = -mvfderiv I f 1 X := by
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, V) f 1
  swap
  · simp only [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf, ContinuousLinearMap.comp_zero,
      zero_apply, map_zero, neg_zero]
  have hfun : (L ∘ f : G → V) = f ∘ fun g : G ↦ g⁻¹ := funext hL
  rw [← L.mvfderiv_comp_apply hf, hfun, mvfderiv_comp_apply_of_eq 1 hf
    ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero) inv_one,
    GroupLieAlgebra.mfderiv_inv_one_apply, map_neg]

namespace MonoidHom

/-- The differential at the identity of a homomorphism from a real Lie group to the unitary elements
of a normed star algebra has skew-adjoint values. -/
theorem star_mvfderiv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I 1 G] {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [StarRing R] [StarModule ℝ R] [ContinuousStar R] (φ : G →* R) (hφ : ∀ g, φ g ∈ unitary R)
    (X : GroupLieAlgebra I G) :
    star (mvfderiv I φ 1 X) = -mvfderiv I φ 1 X :=
  TauCeti.Lie.map_mvfderiv_one_eq_neg φ (starL' ℝ : R ≃L[ℝ] R).toContinuousLinearMap
    (fun g ↦ left_inv_eq_right_inv (Unitary.star_mul_self_of_mem (hφ g))
      (map_mul_eq_one φ (mul_inv_cancel g))) X

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The differential at the identity of a representation by orthogonal matrices has skew-symmetric
values. -/
theorem transpose_mvfderiv_one {K : Type*} [NormedCommRing K] [NormedAlgebra 𝕜 K]
    (ρ : G →* Matrix n n K) (hρ : ∀ g, ρ g ∈ Matrix.orthogonalGroup n K)
    (X : GroupLieAlgebra I G) :
    (mvfderiv I ρ 1 X)ᵀ = -mvfderiv I ρ 1 X := by
  let L : Matrix n n K →L[𝕜] Matrix n n K :=
    ⟨(Matrix.transposeLinearEquiv n n 𝕜 K).toLinearMap, continuous_id.matrix_transpose⟩
  refine TauCeti.Lie.map_mvfderiv_one_eq_neg ρ L (fun g ↦ ?_) X
  exact left_inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff' n K).1 (hρ g))
    (map_mul_eq_one ρ (mul_inv_cancel g))

/-- The differential at the identity of a representation of a real Lie group by unitary matrices has
skew-Hermitian values. -/
theorem conjTranspose_mvfderiv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I 1 G] {K : Type*} [RCLike K]
    (ρ : G →* Matrix n n K) (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup n K)
    (X : GroupLieAlgebra I G) :
    (mvfderiv I ρ 1 X)ᴴ = -mvfderiv I ρ 1 X :=
  have := Matrix.linftyOpContinuousStar n K
  ρ.star_mvfderiv_one hρ X

end MonoidHom
