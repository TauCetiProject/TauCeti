/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Basic
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# The Lie algebra of a structure group inside the matrices

Let `S` be a compact matrix structure group with Lie algebra `𝔤` (`S.NormedLieAlgebra`). This file
gives the inclusion of `𝔤` in the matrices as a continuous linear map, and a continuous linear
projection of the matrices onto `𝔤`. They carry `𝔤`-valued forms to matrix-valued ones and back:
the matrix-valued one-form underlying `A : E → E →L[ℝ] S.NormedLieAlgebra` is
`fun x => S.toMatrixCLM ∘L A x`.

The matrices carry the topology of the Frobenius norm.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.toMatrixCLM`: the inclusion.
* `TauCeti.CompactMatrixStructureGroup.ofMatrixCLM`: a projection onto the Lie algebra, with
  `TauCeti.CompactMatrixStructureGroup.ofMatrixCLM_coe` and
  `TauCeti.CompactMatrixStructureGroup.coe_ofMatrixCLM`.
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix.Norms.Frobenius

namespace TauCeti.CompactMatrixStructureGroup

-- The topology of the matrices is written out, since `Matrix n n ℂ` in the type of a continuous
-- linear map would elaborate with the product topology, which is equal to that of the norm but not
-- reducibly so.

variable {n : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)

/-- The inclusion of the Lie algebra in the matrices, as a continuous linear map for the topology of
the Frobenius norm. -/
def toMatrixCLM : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) S.NormedLieAlgebra _ _
    (Matrix n n ℂ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ :=
  LinearMap.toContinuousLinearMap (S.group.matrixLieAlgebra.toSubmodule.subtype ∘ₗ
    S.lieEquivMatrixLieAlgebra.toLinearEquiv.toLinearMap)

/-- Evaluation of `toMatrixCLM`. -/
@[simp]
theorem toMatrixCLM_apply (X : S.NormedLieAlgebra) :
    S.toMatrixCLM X = (X : Matrix n n ℂ) := by simp [toMatrixCLM]

/-- The inclusion of the Lie algebra in the matrices has a continuous linear left inverse. -/
theorem hasLeftInverse_toMatrixCLM : S.toMatrixCLM.HasLeftInverse :=
  .of_injective_of_finiteDimensional fun X Y h =>
    NormedLieAlgebra.coe_injective S (by simpa using h)

/-- A continuous linear projection of the matrices onto the Lie algebra: a chosen left inverse of
`toMatrixCLM`. -/
def ofMatrixCLM : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n ℂ)
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ S.NormedLieAlgebra _ _ _ _ :=
  S.hasLeftInverse_toMatrixCLM.leftInverse

/-- The projection `ofMatrixCLM` fixes the elements of the Lie algebra. -/
@[simp]
theorem ofMatrixCLM_coe (X : S.NormedLieAlgebra) : S.ofMatrixCLM (X : Matrix n n ℂ) = X := by
  rw [← toMatrixCLM_apply]
  exact S.hasLeftInverse_toMatrixCLM.leftInverse_leftInverse X

/-- On matrices in the Lie algebra, the projection `ofMatrixCLM` is the identity. -/
theorem coe_ofMatrixCLM {M : Matrix n n ℂ} (hM : M ∈ S.group.matrixLieAlgebra) :
    (S.ofMatrixCLM M : Matrix n n ℂ) = M :=
  congrArg (fun X : S.NormedLieAlgebra => (X : Matrix n n ℂ)) (S.ofMatrixCLM_coe ⟨⟨M, hM⟩⟩)

end TauCeti.CompactMatrixStructureGroup
