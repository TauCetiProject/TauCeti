/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.Matrix.BaseChange
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic

/-!
# The complexified Lie algebra of `GLₙ(ℝ)`

The Lie algebra of the Lie group `GLₙ(ℝ)` is `𝔤𝔩ₙ(ℝ)`
(`TauCeti.Lie.groupLieAlgebraUnitsLieEquiv`), so its complexification is `𝔤𝔩ₙ(ℂ)`, the Lie algebra
of complex matrices with the commutator bracket. Under this identification `1 ⊗ X` corresponds to
the entrywise image of the real matrix `X`. The entries of `s ↦ exp (s X)` have the entries of `X`
as derivatives at `0`.

## Main definitions

* `TauCeti.Lie.complexGroupLieAlgebraGLLieEquiv n`: the isomorphism
  `ℂ ⊗ Lie(GLₙ(ℝ)) ≃ 𝔤𝔩ₙ(ℂ)`.

## Main results

* `TauCeti.Lie.hasDerivAt_expUnit_smul_entry`: the derivatives of the entries of `exp (s X)` at `0`.

## Implementation notes

The Lie group structure on `GLₙ(ℝ)` is the one of the units of the normed algebra of matrices, for
the `ℓ²` operator norm: `open scoped Matrix.Norms.L2Operator` together with the local instance
`Matrix.l2OpNormedAlgebraReal`.
-/

public section

noncomputable section

open Matrix
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator TensorProduct

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Lie

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- **The complexified Lie algebra of `GLₙ(ℝ)` is `𝔤𝔩ₙ(ℂ)`**: `c ⊗ X` corresponds to `c` times the
entrywise image of the real matrix `X`. -/
def complexGroupLieAlgebraGLLieEquiv :
    ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) ≃ₗ⁅ℂ⁆ Matrix n n ℂ :=
  (LieEquiv.baseChange ℂ (groupLieAlgebraUnitsLieEquiv (R := Matrix n n ℝ))).trans
    (matrixBaseChangeLieEquiv n ℝ ℂ)

variable {n}

/-- The identification of the complexified Lie algebra on pure tensors. -/
@[simp]
theorem complexGroupLieAlgebraGLLieEquiv_tmul (c : ℂ) (X : Matrix n n ℝ) :
    complexGroupLieAlgebraGLLieEquiv n
        (c ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ))) =
      c • X.map (algebraMap ℝ ℂ) :=
  (congrArg (matrixBaseChangeLieEquiv n ℝ ℂ)
    ((LieEquiv.baseChange_tmul ℂ (groupLieAlgebraUnitsLieEquiv (R := Matrix n n ℝ)) c X).trans
      (congrArg (c ⊗ₜ[ℝ] ·) (groupLieAlgebraUnitsLieEquiv_apply (R := Matrix n n ℝ) X)))).trans
        (matrixBaseChangeLieEquiv_tmul n ℝ ℂ c X)

/-- The entrywise image of a real matrix `X` corresponds to `1 ⊗ X`. -/
theorem complexGroupLieAlgebraGLLieEquiv_symm_map (X : Matrix n n ℝ) :
    (complexGroupLieAlgebraGLLieEquiv n).symm (X.map (algebraMap ℝ ℂ)) =
      1 ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ)) := by
  have h := complexGroupLieAlgebraGLLieEquiv_tmul 1 X
  rw [one_smul] at h
  exact (LinearEquiv.symm_apply_eq (complexGroupLieAlgebraGLLieEquiv n).toLinearEquiv).mpr h.symm

/-- The entries of the one-parameter subgroup `s ↦ exp (s X)` of `GLₙ(ℝ)` have the entries of `X`
as derivatives at `0`. -/
theorem hasDerivAt_expUnit_smul_entry (X : Matrix n n ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ (TauCeti.expUnit (s • X) : GL n ℝ) i j) (X i j) 0 := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) (TauCeti.hasDerivAt_expUnitHom_val_zero X)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  · rw [LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply]
  · rw [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply,
      TauCeti.expUnitHom_apply]

end TauCeti.Lie
