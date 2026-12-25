/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivation
public import TauCeti.Algebra.LieRinehartAlgebra.EnvelopingAlgebra.Module

/-!
# The enveloping algebra of the derivations of a polynomial ring

For the polynomial ring `R[X]` and the Lie–Rinehart algebra of its derivations, the class of `d/dX`
and the class of `X` in the enveloping algebra satisfy the Weyl relation `∂ * X - X * ∂ = 1`. In
particular the enveloping algebra is not commutative, unless `R` is the zero ring.
-/

public section

open Polynomial

namespace TauCeti.LieRinehartAlgebra.EnvelopingAlgebra

variable (R : Type*) [CommRing R]

/-- The Weyl relation `∂ * X - X * ∂ = 1` in the enveloping algebra of the derivations of `R[X]`,
where `∂` is the class of `d/dX`. -/
theorem ιLie_derivative_mul_ιAlg_X_sub :
    ιLie R R[X] (Derivation R R[X] R[X]) derivative' * ιAlg R R[X] _ X -
      ιAlg R R[X] _ X * ιLie R R[X] (Derivation R R[X] R[X]) derivative' = 1 := by
  rw [ιLie_mul_ιAlg_sub, Derivation.bracket_eq_fun, derivative'_apply, derivative_X, map_one]

/-- Over a nontrivial ring, the enveloping algebra of the derivations of `R[X]` is not
commutative. -/
theorem not_isMulCommutative_derivation_polynomial [Nontrivial R] :
    ¬ IsMulCommutative (EnvelopingAlgebra R R[X] (Derivation R R[X] R[X])) := fun h ↦ by
  have hW := ιLie_derivative_mul_ιAlg_X_sub R
  rw [h.is_comm.comm, sub_self] at hW
  exact zero_ne_one hW

end TauCeti.LieRinehartAlgebra.EnvelopingAlgebra
