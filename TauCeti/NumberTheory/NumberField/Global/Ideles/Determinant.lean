/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic

/-!
# The determinant of a rational matrix in the adelic general linear group

For a Dedekind domain `R` with fraction field `K`, adeles `𝔸 = 𝔸[R, K]` and a finite type `ι`,
the determinant of the image in `GL_ι(𝔸)` of a matrix `γ ∈ GL_ι(K)` is the principal idele of
`det γ`.

## Main results

* `Matrix.GeneralLinearGroup.det_map_eq_unitEmbedding`: the determinant of the image in
  `GL_ι(𝔸[R, K])` of a matrix in `GL_ι(K)` is the principal idele of its determinant.
-/

public section

open NumberField
open scoped NumberField.AdeleRing MatrixGroups

namespace Matrix.GeneralLinearGroup

/-- For a Dedekind domain `R` with fraction field `K` and a finite index type `ι`, the determinant
of the image in `GL_ι(𝔸[R, K])` of a matrix in `GL_ι(K)` is the principal idele of its
determinant. -/
@[simp]
theorem det_map_eq_unitEmbedding {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Fintype ι] [DecidableEq ι] (Y : GL ι K) :
    det (map (algebraMap K 𝔸[R, K]) Y) = IdeleGroup.unitEmbedding R K (det Y) := by
  refine Units.ext ?_
  rw [GeneralLinearGroup.map_det, Units.coe_map, IdeleGroup.val_unitEmbedding_apply,
    MonoidHom.coe_ofClass]

end Matrix.GeneralLinearGroup
