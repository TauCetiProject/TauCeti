/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Ring

/-!
# Derivatives of the Legendre polynomials

The Legendre polynomial `Pₙ(z)` is Mathlib's shifted polynomial at `(1 − z)/2`.
The chain rule gives `TauCeti.hasDerivAt_legP` and its simp form `TauCeti.deriv_legP`
over any nontrivially normed field.
-/

public section

open Polynomial

namespace TauCeti

/-- The derivative of the Legendre polynomial `Pₙ(z) = P*ₙ((1 − z)/2)` at an argument
`z` of a nontrivially normed field is `−P*ₙ′((1 − z)/2) / 2`. -/
theorem hasDerivAt_legP {K : Type*} [NontriviallyNormedField K] (n : ℕ) (z : K) :
    HasDerivAt (fun w : K => ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - w) / 2))
      (-((derivative (shiftedLegendre n)).map (Int.castRingHom K)).eval ((1 - z) / 2) / 2) z := by
  have h := HasDerivAt.comp z (((shiftedLegendre n).map (Int.castRingHom K)).hasDerivAt _)
    (((hasDerivAt_id z).const_sub 1).div_const 2)
  rw [← derivative_map]
  exact h.congr_deriv (by simp only [id]; ring)

/-- The derivative of the Legendre polynomial in terms of the shifted polynomial derivative. -/
@[simp]
theorem deriv_legP {K : Type*} [NontriviallyNormedField K] (n : ℕ) (z : K) :
    deriv (fun w : K => ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - w) / 2)) z =
      -((derivative (shiftedLegendre n)).map (Int.castRingHom K)).eval ((1 - z) / 2) / 2 :=
  (hasDerivAt_legP n z).deriv

end TauCeti
