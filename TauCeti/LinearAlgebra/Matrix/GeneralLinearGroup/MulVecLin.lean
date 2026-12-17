/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Commuting matrices as linear maps
-/

public section

namespace Matrix.GeneralLinearGroup

/-- Commuting invertible matrices induce commuting endomorphisms. -/
theorem commute_mulVecLin {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {x y : GeneralLinearGroup ι R} (h : Commute x y) :
    Commute x.val.mulVecLin y.val.mulVecLin :=
  (h.map (Units.coeHom _)).map (Matrix.toLinAlgEquiv' (n := ι) (R := R))

end Matrix.GeneralLinearGroup
