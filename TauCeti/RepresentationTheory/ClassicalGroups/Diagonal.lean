/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Standard
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Diagonal elements in the standard representation

This file describes the action of invertible diagonal matrices `GeneralLinearGroup.diagonal t` in
the standard representation over a commutative semiring. These are the diagonal torus points used to
compute characters and weight spaces; the matrices themselves, and the torus they form, are in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic`.

## Main statements

* `TauCeti.stdRep_diagGL_apply_basisFun`: every standard basis vector is an eigenvector of a
  diagonal matrix.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15.
-/

public section

open Matrix

universe u

namespace TauCeti

variable {k : Type u} [CommSemiring k] {n : ℕ}

/-- The standard representation acts at `GeneralLinearGroup.diagonal t` by coordinatewise
multiplication. -/
@[simp↓]
theorem stdRep_diagGL_apply (t : Fin n → kˣ) (v : Fin n → k) (i : Fin n) :
    stdRep k n (GeneralLinearGroup.diagonal t) v i = (t i : k) * v i := by
  rw [stdRep_apply_apply, GeneralLinearGroup.coe_diagonal_apply]
  exact Matrix.mulVec_diagonal _ _ _

/-- A diagonal matrix scales each standard basis vector by the corresponding diagonal entry. -/
@[simp↓]
theorem stdRep_diagGL_apply_basisFun (t : Fin n → kˣ) (i : Fin n) :
    stdRep k n (GeneralLinearGroup.diagonal t) (Pi.basisFun k (Fin n) i) =
      (t i : k) • Pi.basisFun k (Fin n) i := by
  ext j
  rw [stdRep_diagGL_apply]
  by_cases hji : j = i
  · subst j
    simp
  · simp [Pi.basisFun_apply, hji]

end TauCeti
