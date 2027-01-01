/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic
public import TauCeti.RepresentationTheory.Charpoly

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.ClassFunction

/-!
# Characteristic polynomials of representations with rational matrix coefficients

Let `ρ` be a finite-dimensional representation of `GL n K`, over an infinite field `K`, whose matrix
coefficients are rational functions. The coefficients of the characteristic polynomial of `ρ g` are
rational class functions of `g`, so they depend only on the characteristic polynomial of `g`.

## Main results

* `Representation.charpoly_apply_eq_of_charpoly_eq`: if `g` and `h` have the same characteristic
  polynomial, then so do `ρ g` and `ρ h`.
-/

public section

open Matrix TauCeti.Matrix.GeneralLinearGroup

namespace Representation

/-- **The characteristic polynomial of `ρ g` depends only on that of `g`.** Over an infinite field,
let `ρ` be a finite-dimensional representation of `GL n K` whose matrix coefficients are rational
functions. If `g` and `h` have the same characteristic polynomial, then so do `ρ g` and `ρ h`,
although `g` and `h` need not be conjugate. -/
theorem charpoly_apply_eq_of_charpoly_eq {K : Type*} [Field K] [Infinite K] {n : ℕ} {W : Type*}
    [AddCommGroup W] [Module K W] [Module.Finite K W] (ρ : Representation K (GL (Fin n) K) W)
    (hρ : ∀ (f : Module.Dual K W) (w : W), (fun g => f (ρ g w)) ∈ rationalFunctions K n)
    {g h : GL (Fin n) K}
    (hgh : (g : Matrix (Fin n) (Fin n) K).charpoly = (h : Matrix (Fin n) (Fin n) K).charpoly) :
    (ρ g).charpoly = (ρ h).charpoly := by
  ext i
  exact eq_of_mem_rationalFunctions_of_charpoly_eq
    (ρ.coeff_charpoly_mem_of_forall_dual_apply_mem hρ i)
    (fun a b => by rw [ρ.charpoly_apply_conj]) hgh

end Representation
