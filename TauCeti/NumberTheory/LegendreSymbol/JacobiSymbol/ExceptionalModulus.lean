/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Conductor
import TauCeti.NumberTheory.DirichletCharacter.CoprimeLevel

/-!
# The Jacobi modulus of a surviving exceptional term

In a prime sum over a residue class modulo `m`, a Jacobi weight of modulus `s` can
retain the contribution of an exceptional character `χ` modulo `m * s` only if their
product factors through `m`. For odd squarefree `s` coprime to `m`, this identifies `s`
exactly: it is the quotient of the conductor of `χ` by its greatest common divisor with
`m`. Thus a single primitive conductor can contribute for at most one such Jacobi modulus.

The application is the uniqueness of the exceptional short modulus in the Jacobi
orthogonality argument of L. Alpöge's *Riemann hypothesis for Dirichlet L-functions*
(<https://github.com/leanprover-community/riemann-hypothesis>). The argument here reads the
modulus directly from the conductor rather than comparing values on a common level.
-/

public section

namespace DirichletCharacter

open TauCeti

/-- If multiplication by the lifted Jacobi character of odd squarefree modulus `s` makes
`χ` descend to the coprime level `m`, then `s` is the part of the conductor outside `m`. -/
theorem conductor_div_gcd_eq_of_mul_jacobiChar_factorsThrough {R : Type*} [CommRing R]
    {m s : ℕ} [NeZero m] [NeZero s] (χ : DirichletCharacter R (m * s))
    (hR : (-1 : R) ≠ 1) (hs : _root_.Odd s) (hsq : Squarefree s) (hms : m.Coprime s)
    (hχ : ((jacobiChar R s).changeLevel (dvd_mul_left s m) * χ).FactorsThrough m) :
    χ.conductor / χ.conductor.gcd m = s := by
  have hcond := χ.conductor_eq_gcd_mul_of_mul_changeLevel_factorsThrough
    (jacobiChar R s) hms (mul_comm _ χ ▸ hχ)
  have hj := (isPrimitive_def _).mp (isPrimitive_jacobiChar_of_odd_squarefree hR hs hsq)
  rw [hj] at hcond
  have hpos := Nat.gcd_pos_of_pos_right χ.conductor (NeZero.pos m)
  exact (congrArg (· / χ.conductor.gcd m) hcond).trans (Nat.mul_div_cancel_left _ hpos)

end DirichletCharacter
