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
the entrywise image of the real matrix `X`.

## Main definitions

* `TauCeti.Lie.complexGroupLieAlgebraGLLieEquiv n`: the isomorphism
  `ℂ ⊗ Lie(GLₙ(ℝ)) ≃ 𝔤𝔩ₙ(ℂ)`.
* `TauCeti.Lie.groupLieAlgebraGLInclusion n`: the inclusion of `Lie(GLₙ(ℝ))` in `𝔤𝔩ₙ(ℂ)`.

## Main results

* `TauCeti.Lie.complexGroupLieAlgebraGLLieEquiv_tmul`: it sends `c ⊗ X` to `c` times the entrywise
  image of `X`.
* `TauCeti.Lie.groupLieAlgebraGLInclusion_injective`: the inclusion of `Lie(GLₙ(ℝ))` in `𝔤𝔩ₙ(ℂ)` is
  injective.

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
      c • X.map (algebraMap ℝ ℂ) := by
  -- The Lie algebra of `GLₙ(ℝ)` is definitionally `Matrix n n ℝ`; `v` is `X` seen as an element of
  -- it, so that the rewriting steps are type-correct.
  let v : GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) := X
  calc complexGroupLieAlgebraGLLieEquiv n (c ⊗ₜ[ℝ] v)
      = matrixBaseChangeLieEquiv n ℝ ℂ
          (LieEquiv.baseChange ℂ (groupLieAlgebraUnitsLieEquiv (R := Matrix n n ℝ))
            (c ⊗ₜ[ℝ] v)) := by
        rw [complexGroupLieAlgebraGLLieEquiv, LieEquiv.trans_apply]
    _ = matrixBaseChangeLieEquiv n ℝ ℂ (c ⊗ₜ[ℝ] X) := by
        rw [LieEquiv.baseChange_tmul, groupLieAlgebraUnitsLieEquiv_apply]
    _ = c • X.map (algebraMap ℝ ℂ) := matrixBaseChangeLieEquiv_tmul n ℝ ℂ c X

/-- The entrywise image of a real matrix `X` corresponds to `1 ⊗ X`. -/
theorem complexGroupLieAlgebraGLLieEquiv_symm_map (X : Matrix n n ℝ) :
    (complexGroupLieAlgebraGLLieEquiv n).symm (X.map (algebraMap ℝ ℂ)) =
      1 ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ)) := by
  -- `X` is used as an element of the Lie algebra of `GLₙ(ℝ)`, which is definitionally
  -- `Matrix n n ℝ`; `rw` does not see through this identification.
  refine (LieEquiv.symm_apply_eq _).mpr ?_
  exact ((complexGroupLieAlgebraGLLieEquiv_tmul 1 X).trans (one_smul ℂ _)).symm

variable (n) in
/-- **The inclusion of the Lie algebra of `GLₙ(ℝ)` in `𝔤𝔩ₙ(ℂ)`**, sending a real matrix to its
entrywise image, as a homomorphism of real Lie algebras. -/
def groupLieAlgebraGLInclusion :
    GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) →ₗ⁅ℝ⁆ Matrix n n ℂ :=
  (AlgHom.toLieHom ((Algebra.ofId ℝ ℂ).mapMatrix (m := n))).comp
    (groupLieAlgebraUnitsLieEquiv (R := Matrix n n ℝ)).toLieHom

/-- The inclusion takes the entrywise image of a real matrix. -/
@[simp]
theorem groupLieAlgebraGLInclusion_apply (X : Matrix n n ℝ) :
    groupLieAlgebraGLInclusion n (X : GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ)) =
      X.map (algebraMap ℝ ℂ) := by
  -- `v` is `X` seen as an element of the Lie algebra of `GLₙ(ℝ)`, definitionally `Matrix n n ℝ`
  let v : GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) := X
  calc groupLieAlgebraGLInclusion n v
      = (groupLieAlgebraUnitsLieEquiv (R := Matrix n n ℝ) v).map (algebraMap ℝ ℂ) := by
        rw [groupLieAlgebraGLInclusion, LieHom.comp_apply, AlgHom.coe_toLieHom,
          AlgHom.mapMatrix_apply, LieEquiv.coe_toLieHom, ← AlgHom.coe_toRingHom,
          Algebra.toRingHom_ofId]
    _ = X.map (algebraMap ℝ ℂ) := by rw [groupLieAlgebraUnitsLieEquiv_apply]

/-- The inclusion of the Lie algebra of `GLₙ(ℝ)` in `𝔤𝔩ₙ(ℂ)` is injective. -/
theorem groupLieAlgebraGLInclusion_injective :
    Function.Injective (groupLieAlgebraGLInclusion n) := by
  intro v w h
  -- `v` and `w` are real matrices, since the Lie algebra of `GLₙ(ℝ)` is definitionally
  -- `Matrix n n ℝ`
  exact Matrix.map_injective (algebraMap ℝ ℂ).injective <|
    (groupLieAlgebraGLInclusion_apply v).symm.trans (h.trans (groupLieAlgebraGLInclusion_apply w))

end TauCeti.Lie
