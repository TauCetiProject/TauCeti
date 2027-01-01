/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.laurentFunctions`, the subalgebra restricted into below, and the characters spanning
-- it; this module also re-exports `TauCeti.weightChar`.
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.LaurentFunctions
-- `Matrix.GeneralLinearGroup.diagonal`, the diagonal embedding of the torus points, and
-- `TauCeti.det_diagGL`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
-- `TauCeti.Matrix.GeneralLinearGroup.rationalFunctions`, restricted along
-- `Matrix.GeneralLinearGroup.diagonal` below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Comp

/-!
# Restricting a rational function on `GL n R` to the diagonal torus

A rational function on `GL n R` restricts along the diagonal embedding
`Matrix.GeneralLinearGroup.diagonal` to a
Laurent function on the torus (`TauCeti.comp_diagGL_mem_laurentFunctions`). The determinant becomes
the product of the coordinates, hence a character, so inverting a power of it stays inside the
algebra; a polynomial in the matrix entries becomes a polynomial in the coordinates, because an
off-diagonal entry of a diagonal matrix vanishes and a diagonal one is a coordinate.

This is the step that lets the weight theory of `GL n k` be run inside the algebra of Laurent
functions built in `TauCeti.LinearAlgebra.Basis.DiagonalTorus.LaurentFunctions`, where distinct
characters are linearly independent and a weight can therefore be read off an expansion.

## Main results

* `TauCeti.entry_diagGL_mem_laurentFunctions`: the matrix entries restrict to Laurent functions on
  the diagonal torus.
* `TauCeti.comp_diagGL_mem_laurentFunctions`: so does every rational function on `GL n R`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15.
-/

public section

open Matrix

universe u

namespace TauCeti

variable {R : Type u} [CommRing R] {n : ℕ}

/-- A matrix entry of a diagonal matrix, as a function of the point of the torus, is a Laurent
function: off the diagonal it vanishes, and on the diagonal it is a coordinate. -/
theorem entry_diagGL_mem_laurentFunctions (p : Fin n × Fin n) :
    (fun t : Fin n → Rˣ ↦ (GeneralLinearGroup.diagonal t : Matrix (Fin n) (Fin n) R) p.1 p.2)
      ∈ laurentFunctions R (Fin n) := by
  by_cases hp : p.1 = p.2
  · have h : (fun t : Fin n → Rˣ ↦ (GeneralLinearGroup.diagonal t : Matrix (Fin n) (Fin n) R) p.1
      p.2)
        = ⇑(weightCharHom R (Pi.single p.1 1)) := by
      funext t
      rw [GeneralLinearGroup.coe_diagonal_apply_apply, weightCharHom_single]
      simp [hp]
    rw [h]
    exact weightCharHom_mem_laurentFunctions R _
  · have h : (fun t : Fin n → Rˣ ↦ (GeneralLinearGroup.diagonal t : Matrix (Fin n) (Fin n) R) p.1
      p.2) = 0 := by
      funext t
      rw [GeneralLinearGroup.coe_diagonal_apply_apply]
      simp [hp]
    rw [h]
    exact zero_mem _

/-- **A rational function on `GL n R` restricts to a Laurent function on the diagonal torus.**
The matrix entries restrict to Laurent functions
(`TauCeti.entry_diagGL_mem_laurentFunctions`), and the determinant of a diagonal matrix is the
product of its coordinates, a character, whose inverse is again a character. -/
theorem comp_diagGL_mem_laurentFunctions {f : GL (Fin n) R → R}
    (hf : f ∈ Matrix.GeneralLinearGroup.rationalFunctions R n) :
    (fun t : Fin n → Rˣ ↦ f (GeneralLinearGroup.diagonal t)) ∈ laurentFunctions R (Fin n) := by
  refine Matrix.GeneralLinearGroup.comp_mem_of_mem_rationalFunctions hf
    (fun i j ↦ entry_diagGL_mem_laurentFunctions (i, j)) ?_
  convert weightCharHom_mem_laurentFunctions R (fun _ : Fin n ↦ -1) using 1
  funext t
  rw [det_diagGL, weightCharHom_const, _root_.zpow_neg_one]

end TauCeti
