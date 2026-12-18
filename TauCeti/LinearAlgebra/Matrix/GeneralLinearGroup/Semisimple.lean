/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Semisimple matrix automorphisms

The natural action of an invertible matrix is semisimple exactly when its action on column
vectors is semisimple.
-/

public section

open Matrix

namespace LinearMap.GeneralLinearGroup

/-- An invertible matrix is semisimple in its natural representation exactly when its matrix
acts semisimply on column vectors. -/
theorem isSemisimple_toLin_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (g : GL m R) :
    IsSemisimple (Matrix.GeneralLinearGroup.toLin g) ↔
      Module.End.IsSemisimple (g : Matrix m m R).mulVecLin := by
  rw [isSemisimple_def, Matrix.GeneralLinearGroup.coe_toLin]

end LinearMap.GeneralLinearGroup
