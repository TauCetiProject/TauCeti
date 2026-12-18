/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.Transpose
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Semisimple matrix automorphisms

The natural action of an invertible matrix is semisimple exactly when its action on column
vectors is semisimple. The theorem `Matrix.GeneralLinearGroup.isSemisimple_inverseTranspose`
shows that inverse transpose preserves semisimplicity.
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

namespace Matrix.GeneralLinearGroup

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The inverse transpose of a semisimple invertible matrix is semisimple. -/
theorem isSemisimple_inverseTranspose {s : GL n K}
    (hs : Module.End.IsSemisimple (s : Matrix n n K).mulVecLin) :
    Module.End.IsSemisimple (inverseTranspose s : Matrix n n K).mulVecLin := by
  have hs_inv : Module.End.IsSemisimple ((s⁻¹ : GL n K) : Matrix n n K).mulVecLin := by
    rw [← LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff, map_inv]
    exact ((LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff s).2 hs).inv
  have hsq := hs_inv.minpoly_squarefree
  rw [Matrix.minpoly_mulVecLin, ← Matrix.minpoly_transpose, ← Matrix.minpoly_mulVecLin,
    ← coe_inverseTranspose] at hsq
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq (minpoly.aeval _ _)

end Matrix.GeneralLinearGroup
