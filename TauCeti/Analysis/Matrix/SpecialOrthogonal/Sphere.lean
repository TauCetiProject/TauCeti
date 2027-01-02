/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpecialOrthogonal
public import TauCeti.Geometry.Sphere.Unitary

/-!
# Special orthogonal matrices acting on the unit sphere

The matrix and operator models of the special orthogonal group act in the same way on the
unit sphere. Transporting the operator action along this identification gives transitivity of
the matrix action when the ambient space has at least two dimensions. The transitivity statement
also holds for the empty unit sphere in dimension zero.
-/

public section

open Matrix Metric

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orthogonal operator corresponding to a special orthogonal matrix acts on the unit sphere
by the same rotation as the matrix. -/
@[simp]
theorem matrixSpecialOrthogonalContinuousMulEquivEuclidean_smul_unitSphere
    (A : Matrix.specialOrthogonalGroup ι ℝ) (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    (matrixSpecialOrthogonalContinuousMulEquivEuclidean ι A :
      unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) • x = A • x := by
  apply Subtype.ext
  rw [Sphere.coe_smul_of_isIsometricSMul, coe_specialUnitaryGroup_smul_unitSphere,
    Submonoid.smul_def, ContinuousLinearMap.smul_def,
    coe_matrixSpecialOrthogonalContinuousMulEquivEuclidean, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply]

/-- Real special orthogonal matrices act transitively on the unit sphere in every ambient
dimension other than one. -/
instance isPretransitive_matrixSpecialOrthogonalGroup_unitSphere
    [Fact (Fintype.card ι ≠ 1)] :
    MulAction.IsPretransitive (Matrix.specialOrthogonalGroup ι ℝ)
      (sphere (0 : EuclideanSpace ℝ ι) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ ι) ≠ 1) :=
    ⟨by simpa only [finrank_euclideanSpace] using (Fact.out : Fintype.card ι ≠ 1)⟩
  let e := matrixSpecialOrthogonalContinuousMulEquivEuclidean ι
  refine MulAction.IsPretransitive.of_smul_eq e.symm fun {A x} ↦ ?_
  simpa only [e, ContinuousMulEquiv.apply_symm_apply, Subgroup.smul_def] using
    (matrixSpecialOrthogonalContinuousMulEquivEuclidean_smul_unitSphere (e.symm A) x).symm

end TauCeti
