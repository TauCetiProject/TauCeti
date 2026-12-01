/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import TauCeti.RingTheory.Polynomial.Resultant.GenericDepressed.Basic

/-!
# The short Weierstrass cubic discriminant

For a Weierstrass curve `W` in short normal form (`W.a₁ = W.a₂ = W.a₃ = 0`), Mathlib's
discriminant is `W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)`
(`WeierstrassCurve.Δ_of_isShortNF` in `Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms`).
Since `TauCeti.depressedDiscr R 3 = -4 X₀³ - 27 X₁²` (`TauCeti.depressedDiscr_three`), `W.Δ` equals
`16` times `TauCeti.depressedDiscr R 3` evaluated at `(W.a₄, W.a₆)`
(`WeierstrassCurve.Δ_eq_sixteen_mul_eval_depressedDiscr`).

## Main results

* `WeierstrassCurve.Δ_eq_sixteen_mul_eval_depressedDiscr`: for a Weierstrass curve `W` in short
  normal form, `W.Δ = 16 * MvPolynomial.eval ![W.a₄, W.a₆] (TauCeti.depressedDiscr R 3)`.
-/

public section

namespace WeierstrassCurve

/-- The discriminant of a Weierstrass curve `W` in short normal form is `16` times
`TauCeti.depressedDiscr R 3` evaluated at `(W.a₄, W.a₆)`. -/
theorem Δ_eq_sixteen_mul_eval_depressedDiscr {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) [W.IsShortNF] :
    W.Δ = 16 * MvPolynomial.eval ![W.a₄, W.a₆] (TauCeti.depressedDiscr R 3) := by
  rw [W.Δ_of_isShortNF, TauCeti.depressedDiscr_three]
  simp [mul_sub]
  ring

end WeierstrassCurve
