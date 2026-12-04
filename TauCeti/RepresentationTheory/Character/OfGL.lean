/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.RepresentationTheory.OfGL

/-!
# Characters of matrix representations

The character of `Representation.ofGL` is the trace of its defining matrix.
-/

public section

namespace Representation

/-- The character of a matrix representation is the trace of its defining matrix. -/
@[simp]
theorem character_ofGL_apply {k G n : Type*} [Field k] [Monoid G]
    [Fintype n] [DecidableEq n] (ρ : G →* Matrix.GeneralLinearGroup n k) (g : G) :
    (ofGL ρ).character g = (ρ g).val.trace := by
  rw [character, ofGL_apply, Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq]

/-- The trace of the invertible matrix associated to `g` by a representation
`ρ : Representation k G (n → k)` equals `ρ.character g`. -/
theorem trace_toLin_symm_asGroupHom {k G n : Type*} [Field k] [Group G]
    [Fintype n] [DecidableEq n] (ρ : Representation k G (n → k)) (g : G) :
    ((Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp ρ.asGroupHom) g).val.trace =
      ρ.character g := by
  rw [← character_ofGL_apply]
  exact congrFun (congrArg Representation.character ρ.ofGL_mapEquiv_toMatrix_asGroupHom) g

end Representation
