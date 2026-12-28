/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Manifold.Instances.Stiefel
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complex

/-!
# The frame of columns of a unitary matrix

The columns of a unitary matrix `A ∈ U(n)` are the images of the standard basis vectors of
`ℂⁿ = EuclideanSpace ℂ (Fin n)` under `A`, so they form a complex orthonormal, in particular a real
orthonormal, `n`-frame of `ℂⁿ`. This file records that frame as a point of the Stiefel manifold
`stiefel (EuclideanSpace ℂ (Fin n)) n` of real orthonormal frames.

## Main declarations

* `Matrix.UnitaryGroup.columnFrame`: the frame of columns of a unitary matrix.
* `Matrix.UnitaryGroup.columnFrame_apply`: its vector `j` is column `j` of the matrix.
* `Matrix.UnitaryGroup.orthonormal_columnFrame`: the columns are complex orthonormal.
* `Matrix.UnitaryGroup.continuous_columnFrame`: the frame depends continuously on the matrix.
-/

public section

noncomputable section

open TauCeti

namespace Matrix.UnitaryGroup

variable {n : ℕ}

/-- The **columns of a unitary matrix**, as a unitary, hence orthonormal, frame of `ℂⁿ`: the images
of the standard basis vectors under the matrix. -/
def columnFrame (A : unitaryGroup (Fin n) ℂ) : stiefel (EuclideanSpace ℂ (Fin n)) n :=
  ⟨fun j ↦ toLinearIsometryEquiv A (EuclideanSpace.single j 1),
    mem_stiefel_iff.2 <| by
      simpa [Function.comp_def] using
        ((EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.comp_linearIsometryEquiv
          (toLinearIsometryEquiv A)).real⟩

/-- The vector `j` of the frame of columns of a unitary matrix is its column `j`. -/
@[simp]
theorem columnFrame_apply (A : unitaryGroup (Fin n) ℂ) (j : Fin n) :
    (columnFrame A : Fin n → EuclideanSpace ℂ (Fin n)) j =
      WithLp.toLp 2 ((A : Matrix (Fin n) (Fin n) ℂ).col j) :=
  toLinearIsometryEquiv_single A j

/-- The columns of a unitary matrix are complex orthonormal. -/
theorem orthonormal_columnFrame (A : unitaryGroup (Fin n) ℂ) :
    Orthonormal ℂ (columnFrame A : Fin n → EuclideanSpace ℂ (Fin n)) := by
  convert (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.comp_linearIsometryEquiv
    (toLinearIsometryEquiv A) using 1
  funext j
  simp [columnFrame]

/-- The frame of columns depends continuously on the unitary matrix. -/
@[fun_prop]
theorem continuous_columnFrame :
    Continuous (columnFrame : unitaryGroup (Fin n) ℂ → stiefel (EuclideanSpace ℂ (Fin n)) n) :=
  Continuous.subtype_mk (continuous_pi fun j ↦
    continuous_toLinearIsometryEquiv_apply (EuclideanSpace.single j 1)) _

end Matrix.UnitaryGroup
