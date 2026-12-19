/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.GeneralLinearGroup.Semisimple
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

namespace Matrix.GeneralLinearGroup

/-- An invertible matrix is semisimple in its natural representation exactly when its matrix
acts semisimply on column vectors. -/
theorem isSemisimple_toLin_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (g : GL m R) :
    LinearMap.GeneralLinearGroup.IsSemisimple (Matrix.GeneralLinearGroup.toLin g) ↔
      Module.End.IsSemisimple (g : Matrix m m R).mulVecLin := by
  rw [LinearMap.GeneralLinearGroup.isSemisimple_def, Matrix.GeneralLinearGroup.coe_toLin]

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A square matrix acts semisimply if and only if its transpose does. -/
@[simp] theorem _root_.Matrix.isSemisimple_mulVecLin_transpose (M : Matrix n n K) :
    Module.End.IsSemisimple Mᵀ.mulVecLin ↔ Module.End.IsSemisimple M.mulVecLin := by
  classical
  have h (A : Matrix n n K) (ha : Module.End.IsSemisimple A.mulVecLin) :
      Module.End.IsSemisimple Aᵀ.mulVecLin := by
    have hsq := ha.minpoly_squarefree
    rw [Matrix.minpoly_mulVecLin, ← Matrix.minpoly_transpose, ← Matrix.minpoly_mulVecLin] at hsq
    exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq (minpoly.aeval _ _)
  exact ⟨fun ht ↦ by simpa only [transpose_transpose] using h _ ht, h M⟩

/-- The inverse transpose of a semisimple invertible matrix is semisimple. -/
theorem isSemisimple_inverseTranspose {s : GL n K}
    (hs : Module.End.IsSemisimple (s : Matrix n n K).mulVecLin) :
    Module.End.IsSemisimple (inverseTranspose s : Matrix n n K).mulVecLin := by
  have hs_inv : Module.End.IsSemisimple ((s⁻¹ : GL n K) : Matrix n n K).mulVecLin := by
    rw [← isSemisimple_toLin_iff, map_inv]
    exact ((isSemisimple_toLin_iff s).2 hs).inv
  rw [coe_inverseTranspose, Matrix.isSemisimple_mulVecLin_transpose]
  exact hs_inv

end Matrix.GeneralLinearGroup
