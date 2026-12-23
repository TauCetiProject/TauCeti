/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.SpecialLinear.Basic
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility

/-!
# The Lie algebra and the exponential of `SL(n, ℝ)`

For any Lie group structure on the topological group `SL(n, ℝ)`, the Lie algebra is `𝔰𝔩(n, ℝ)`, and
in matrix coordinates the exponential is the matrix exponential. For the native Lie group structure
the isomorphism is `Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`; for the others it is
transported along the identity of `SL(n, ℝ)`, which is an isomorphism of Lie groups because
continuous homomorphisms of Lie groups are smooth.

## Main definitions

* `TauCeti.Lie.specialLinearLieEquiv`: the Lie algebra of `SL(n, ℝ)` is `𝔰𝔩(n, ℝ)`.

## Main results

* `Matrix.SpecialLinearGroup.exp_realLieAlgebraLieEquiv`: for the native Lie group structure, the
  exponential of `SL(n, ℝ)` is the matrix exponential.
* `TauCeti.Lie.exp_specialLinearLieEquiv` and `TauCeti.Lie.coe_lieExp_specialLinearLieEquiv_symm`:
  the same for any Lie group structure.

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
  {n : Type*} [Fintype n] [DecidableEq n]

/-- For the native Lie group structure of `SL(n, ℝ)`, the exponential is the matrix exponential. -/
theorem Matrix.SpecialLinearGroup.exp_realLieAlgebraLieEquiv
    (X : LeftInvariantDerivation 𝓘(ℝ, Model n ℝ) (SpecialLinearGroup n ℝ)) :
    NormedSpace.exp (realLieAlgebraLieEquiv n X : Matrix n n ℝ) = lieExp X := by
  have h : toGLRealSmoothHom n ℝ (lieExp X) = lieExp _ :=
    map_lieExp (toGLRealSmoothHom n ℝ) X
  rw [toGLRealSmoothHom_apply, lieExp_eq_expUnit, ← unitsLieAlgebraLieEquiv_apply] at h
  rw [coe_realLieAlgebraLieEquiv_apply, ← expUnit_coe, ← h]
  exact coe_GL_coe_matrix _

namespace TauCeti.Lie

variable [ChartedSpace HE (SpecialLinearGroup n ℝ)] [LieGroup I ∞ (SpecialLinearGroup n ℝ)]

variable (n) in
/-- **The Lie algebra of `SL(n, ℝ)` is `𝔰𝔩(n, ℝ)`**, for any Lie group structure on `SL(n, ℝ)`: the
isomorphism is `Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`, transported along the identity
to the native Lie group structure. It is determined by `TauCeti.Lie.exp_specialLinearLieEquiv`. -/
def specialLinearLieEquiv :
    LeftInvariantDerivation I (SpecialLinearGroup n ℝ) ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl n ℝ :=
  ((ContinuousMulEquiv.refl _).lieEquiv I 𝓘(ℝ, Model n ℝ)).trans (realLieAlgebraLieEquiv n)

variable (n) in
/-- For the native Lie group structure of `SL(n, ℝ)`, `TauCeti.Lie.specialLinearLieEquiv` is the
isomorphism `Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`. -/
theorem specialLinearLieEquiv_eq_realLieAlgebraLieEquiv :
    specialLinearLieEquiv 𝓘(ℝ, Model n ℝ) n = realLieAlgebraLieEquiv n := by
  refine LieEquiv.ext fun X ↦ ?_
  rw [specialLinearLieEquiv, ContinuousMulEquiv.lieEquiv_refl, LieEquiv.trans_apply,
    LieEquiv.refl_apply]

/-- The exponential of `SL(n, ℝ)` is the matrix exponential. -/
theorem exp_specialLinearLieEquiv (X : LeftInvariantDerivation I (SpecialLinearGroup n ℝ)) :
    NormedSpace.exp (specialLinearLieEquiv I n X : Matrix n n ℝ) = lieExp X := by
  rw [specialLinearLieEquiv, LieEquiv.trans_apply, exp_realLieAlgebraLieEquiv,
    ← ContinuousMulEquiv.map_lieExp, ContinuousMulEquiv.refl_apply]

/-- The matrix of `exp X` in `SL(n, ℝ)`, for a trace-zero matrix `X`. -/
@[simp]
theorem coe_lieExp_specialLinearLieEquiv_symm (X : LieAlgebra.SpecialLinear.sl n ℝ) :
    ((lieExp ((specialLinearLieEquiv I n).symm X) : SpecialLinearGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (X : Matrix n n ℝ) := by
  rw [← exp_specialLinearLieEquiv, LieEquiv.apply_symm_apply]

end TauCeti.Lie
