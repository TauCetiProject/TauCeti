/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.SpecialLinear.Basic

/-!
# The Lie algebra and the exponential of `SL(n, 𝕜)`

Let `𝕜` be `ℝ` or `ℂ`. For any real Lie group structure on the topological group `SL(n, 𝕜)`, the
Lie algebra is `𝔰𝔩(n, 𝕜)`, with scalars restricted to `ℝ`, and in matrix coordinates the exponential
is the matrix exponential. For the native Lie group structure the isomorphism is
`Matrix.SpecialLinearGroup.lieAlgebraLieEquiv`; for the others it is transported along the identity
of `SL(n, 𝕜)`, which is an isomorphism of Lie groups because continuous homomorphisms of Lie groups
are smooth. For `𝕜 = ℝ` the statements are repeated for `𝔰𝔩(n, ℝ)` itself, without the restriction
of scalars from `ℝ` to `ℝ`.

## Main definitions

* `TauCeti.Lie.specialLinearLieEquiv`: the real Lie algebra of `SL(n, 𝕜)` is `𝔰𝔩(n, 𝕜)`.
* `TauCeti.Lie.realSpecialLinearLieEquiv`: the Lie algebra of `SL(n, ℝ)` is `𝔰𝔩(n, ℝ)`.

## Main results

* `LeftInvariantDerivation.exp_specialLinearGroupLieAlgebraLieEquiv` and
  `LeftInvariantDerivation.exp_specialLinearGroupRealLieAlgebraLieEquiv`: for the native Lie
  group structure, the exponential is the matrix exponential.
* `TauCeti.Lie.exp_specialLinearLieEquiv` and `TauCeti.Lie.exp_realSpecialLinearLieEquiv`, with
  `TauCeti.Lie.coe_lieExp_specialLinearLieEquiv_symm` and
  `TauCeti.Lie.coe_lieExp_realSpecialLinearLieEquiv_symm`: the same for any Lie group structure.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222
  (2015), Proposition 3.23 (the special linear Lie algebra).
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HE : Type*} [TopologicalSpace HE] (I : ModelWithCorners ℝ E HE)
  {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- For the native Lie group structure of `SL(n, 𝕜)`, the exponential is the matrix exponential. -/
theorem LeftInvariantDerivation.exp_specialLinearGroupLieAlgebraLieEquiv
    (X : LeftInvariantDerivation 𝓘(ℝ, Model n 𝕜) (SpecialLinearGroup n 𝕜)) :
    NormedSpace.exp (RestrictScalars.addEquiv ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜)
      (lieAlgebraLieEquiv n 𝕜 X) : Matrix n n 𝕜) = lieExp X := by
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := normedAlgebraRatOfReal
  have h : toGLRealSmoothHom n 𝕜 (lieExp X) = lieExp _ :=
    map_lieExp (toGLRealSmoothHom n 𝕜) X
  rw [toGLRealSmoothHom_apply, lieExp_eq_expUnit, ← unitsLieAlgebraLieEquiv_apply] at h
  rw [coe_lieAlgebraLieEquiv_apply, ← expUnit_coe, ← h]
  exact coe_GL_coe_matrix _

/-- For the native Lie group structure of `SL(n, ℝ)`, the exponential is the matrix exponential. -/
theorem LeftInvariantDerivation.exp_specialLinearGroupRealLieAlgebraLieEquiv
    (X : LeftInvariantDerivation 𝓘(ℝ, Model n ℝ) (SpecialLinearGroup n ℝ)) :
    NormedSpace.exp (realLieAlgebraLieEquiv n X : Matrix n n ℝ) = lieExp X := by
  rw [← X.exp_specialLinearGroupLieAlgebraLieEquiv, coe_realLieAlgebraLieEquiv_apply,
    coe_lieAlgebraLieEquiv_apply]

namespace TauCeti.Lie

section RCLike

variable [ChartedSpace HE (SpecialLinearGroup n 𝕜)] [LieGroup I ∞ (SpecialLinearGroup n 𝕜)]

variable (n 𝕜) in
/-- **The real Lie algebra of `SL(n, 𝕜)` is `𝔰𝔩(n, 𝕜)`**, for any real Lie group structure on
`SL(n, 𝕜)`: the isomorphism is `Matrix.SpecialLinearGroup.lieAlgebraLieEquiv`, transported along the
identity to the native Lie group structure. It is determined by
`TauCeti.Lie.exp_specialLinearLieEquiv`. -/
def specialLinearLieEquiv :
    LeftInvariantDerivation I (SpecialLinearGroup n 𝕜) ≃ₗ⁅ℝ⁆
      RestrictScalars ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜) :=
  ((ContinuousMulEquiv.refl _).lieEquiv I 𝓘(ℝ, Model n 𝕜)).trans (lieAlgebraLieEquiv n 𝕜)

variable (n 𝕜) in
/-- For the native Lie group structure of `SL(n, 𝕜)`, `TauCeti.Lie.specialLinearLieEquiv` is the
isomorphism `Matrix.SpecialLinearGroup.lieAlgebraLieEquiv`. -/
theorem specialLinearLieEquiv_eq_lieAlgebraLieEquiv :
    specialLinearLieEquiv 𝓘(ℝ, Model n 𝕜) n 𝕜 = lieAlgebraLieEquiv n 𝕜 := by
  refine LieEquiv.ext fun X ↦ ?_
  rw [specialLinearLieEquiv, ContinuousMulEquiv.lieEquiv_refl, LieEquiv.trans_apply,
    LieEquiv.refl_apply]

/-- The exponential of `SL(n, 𝕜)` is the matrix exponential. -/
theorem exp_specialLinearLieEquiv (X : LeftInvariantDerivation I (SpecialLinearGroup n 𝕜)) :
    NormedSpace.exp (RestrictScalars.addEquiv ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜)
      (specialLinearLieEquiv I n 𝕜 X) : Matrix n n 𝕜) = lieExp X := by
  rw [specialLinearLieEquiv, LieEquiv.trans_apply,
    LeftInvariantDerivation.exp_specialLinearGroupLieAlgebraLieEquiv,
    ← ContinuousMulEquiv.map_lieExp, ContinuousMulEquiv.refl_apply]

/-- The matrix of `exp X` in `SL(n, 𝕜)`, for a trace-zero matrix `X`. -/
@[simp]
theorem coe_lieExp_specialLinearLieEquiv_symm
    (X : RestrictScalars ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜)) :
    ((lieExp ((specialLinearLieEquiv I n 𝕜).symm X) : SpecialLinearGroup n 𝕜) : Matrix n n 𝕜) =
      NormedSpace.exp (RestrictScalars.addEquiv ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜) X :
        Matrix n n 𝕜) := by
  rw [← exp_specialLinearLieEquiv, LieEquiv.apply_symm_apply]

end RCLike

section Real

variable [ChartedSpace HE (SpecialLinearGroup n ℝ)] [LieGroup I ∞ (SpecialLinearGroup n ℝ)]

variable (n) in
/-- **The Lie algebra of `SL(n, ℝ)` is `𝔰𝔩(n, ℝ)`**, for any Lie group structure on `SL(n, ℝ)`,
without the restriction of scalars from `ℝ` to `ℝ` in `TauCeti.Lie.specialLinearLieEquiv`. It is
determined by `TauCeti.Lie.exp_realSpecialLinearLieEquiv`. -/
def realSpecialLinearLieEquiv :
    LeftInvariantDerivation I (SpecialLinearGroup n ℝ) ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl n ℝ :=
  ((ContinuousMulEquiv.refl _).lieEquiv I 𝓘(ℝ, Model n ℝ)).trans (realLieAlgebraLieEquiv n)

variable (n) in
/-- For the native Lie group structure of `SL(n, ℝ)`, `TauCeti.Lie.realSpecialLinearLieEquiv` is the
isomorphism `Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`. -/
theorem realSpecialLinearLieEquiv_eq_realLieAlgebraLieEquiv :
    realSpecialLinearLieEquiv 𝓘(ℝ, Model n ℝ) n = realLieAlgebraLieEquiv n := by
  refine LieEquiv.ext fun X ↦ ?_
  rw [realSpecialLinearLieEquiv, ContinuousMulEquiv.lieEquiv_refl, LieEquiv.trans_apply,
    LieEquiv.refl_apply]

/-- The trace-zero matrices given by `TauCeti.Lie.realSpecialLinearLieEquiv` and
`TauCeti.Lie.specialLinearLieEquiv` agree. -/
theorem coe_realSpecialLinearLieEquiv_eq_coe_specialLinearLieEquiv
    (X : LeftInvariantDerivation I (SpecialLinearGroup n ℝ)) :
    (realSpecialLinearLieEquiv I n X : Matrix n n ℝ) =
      RestrictScalars.addEquiv ℝ ℝ (LieAlgebra.SpecialLinear.sl n ℝ)
        (specialLinearLieEquiv I n ℝ X) := by
  rw [realSpecialLinearLieEquiv, specialLinearLieEquiv, LieEquiv.trans_apply, LieEquiv.trans_apply,
    coe_realLieAlgebraLieEquiv_apply, coe_lieAlgebraLieEquiv_apply]

/-- The exponential of `SL(n, ℝ)` is the matrix exponential. -/
theorem exp_realSpecialLinearLieEquiv (X : LeftInvariantDerivation I (SpecialLinearGroup n ℝ)) :
    NormedSpace.exp (realSpecialLinearLieEquiv I n X : Matrix n n ℝ) = lieExp X := by
  rw [coe_realSpecialLinearLieEquiv_eq_coe_specialLinearLieEquiv, exp_specialLinearLieEquiv]

/-- The matrix of `exp X` in `SL(n, ℝ)`, for a trace-zero matrix `X`. -/
@[simp]
theorem coe_lieExp_realSpecialLinearLieEquiv_symm (X : LieAlgebra.SpecialLinear.sl n ℝ) :
    ((lieExp ((realSpecialLinearLieEquiv I n).symm X) : SpecialLinearGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (X : Matrix n n ℝ) := by
  rw [← exp_realSpecialLinearLieEquiv, LieEquiv.apply_symm_apply]

end Real

end TauCeti.Lie
