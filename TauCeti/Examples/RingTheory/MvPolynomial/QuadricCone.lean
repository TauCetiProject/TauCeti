/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Rescale
public import Mathlib.Basic.Real.Basic

import TauCeti.Algebra.Order.Ring.Square

/-!
# Scalar choices in the Cox presentation of the quadric cone

For the cone with equation `xy = z²`, the polynomial presentation for a choice of unit
`a` sends the three base coordinates to `a u²`, `a v²` and `a u v`.
Over ℝ there is no algebra map over the cone from the presentation with `a = 1` to
the one with `a = -1`, even after forgetting the parity grading. By
`TauCeti.exists_algHom_C_mul_X_mul_X_iff` in `TauCeti.RingTheory.MvPolynomial.Rescale`,
such a map would make `-1` a real square. For the corresponding criterion for
automorphisms, see `Units.exists_algEquiv_C_mul_X_mul_X_iff`.
-/

public section

open MvPolynomial

namespace TauCeti.Examples.QuadricCone

/-- Over the reals, the positive and negative presentations of the quadric
cone admit no algebra map from the former to the latter over the base. -/
theorem not_exists_algHom_X_mul_X_eq_neg :
    ¬ ∃ f : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ, ∀ i j : Fin 2,
      f (X i * X j) = -(X i * X j) := by
  intro h
  have h' := (exists_algHom_C_mul_X_mul_X_iff (σ := Fin 2) (1 : ℝ) (-1)).mp (by simpa using h)
  exact not_isSquare_neg_one (R := ℝ) (by simpa only [one_mul, isSquare_iff_exists_sq] using h')

end TauCeti.Examples.QuadricCone
