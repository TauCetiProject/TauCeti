/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.RepresentationTheory.AsGroupHom

/-!
# Characters of matrix representations

The character of `Representation.ofGL` is the trace of its defining matrix, and the character of any
representation is the trace of its matrix form in a basis.
-/

public section

namespace Representation

/-- The character of a matrix representation is the trace of its defining matrix. -/
@[simp]
theorem character_ofGL_apply {k G n : Type*} [Field k] [Monoid G]
    [Fintype n] [DecidableEq n] (ρ : G →* Matrix.GeneralLinearGroup n k) (g : G) :
    (ofGL ρ).character g = (ρ g).val.trace := by
  rw [character, ofGL_apply, Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq]

/-- The trace of the matrix form of a representation in any finite basis is its character. -/
theorem trace_matrixHom {k G V n : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    [Fintype n] [DecidableEq n] (ρ : Representation k G V) (b : Module.Basis n k V) (g : G) :
    (ρ.matrixHom b g).val.trace = ρ.character g := by
  rw [coe_matrixHom, character, LinearMap.trace_eq_matrix_trace k b]

end Representation
