/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.GeneralLinearGroup.Semisimple
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.Transpose

/-!
# Semisimple matrix automorphisms

The natural action of an invertible matrix is semisimple exactly when its action on column
vectors is semisimple. The theorem `Matrix.GeneralLinearGroup.isSemisimple_inverseTranspose`
shows that inverse transpose preserves semisimplicity.
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

/-- An invertible matrix is semisimple in its natural representation exactly when its matrix
acts semisimply on column vectors. -/
theorem isSemisimple_toLin_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (g : GL m R) :
    LinearMap.GeneralLinearGroup.IsSemisimple (Matrix.GeneralLinearGroup.toLin g) ↔
      Module.End.IsSemisimple (g : Matrix m m R).mulVecLin := by
  rw [LinearMap.GeneralLinearGroup.isSemisimple_def, Matrix.GeneralLinearGroup.coe_toLin]

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The inverse transpose of a semisimple invertible matrix is semisimple. -/
theorem isSemisimple_inverseTranspose {s : GL n K}
    (hs : Module.End.IsSemisimple (s : Matrix n n K).mulVecLin) :
    Module.End.IsSemisimple (inverseTranspose s : Matrix n n K).mulVecLin := by
  have hs_inv : Module.End.IsSemisimple ((s⁻¹ : GL n K) : Matrix n n K).mulVecLin := by
    rw [← isSemisimple_toLin_iff, map_inv]
    exact ((isSemisimple_toLin_iff s).2 hs).inv
  rw [coe_inverseTranspose, Matrix.isSemisimple_mulVecLin_transpose_iff]
  exact hs_inv

end Matrix.GeneralLinearGroup
