/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quadratic forms on `R³` in coordinates

A quadratic form `Q` on `R³` over a commutative ring `R` is determined by six values: `Q` at the
three standard basis vectors and its polar form at the three pairs of them. This holds in every
characteristic, also where `2` is not invertible.

## Main statements

* `QuadraticMap.apply_fin_three`: the expansion
  `Q v = Σ vᵢ² Q(eᵢ) + Σ_{i < j} vᵢ vⱼ polar Q eᵢ eⱼ`.

`QuadraticMap.eval_toMvPolynomial` in `TauCeti.LinearAlgebra.QuadraticForm.MvPolynomial` gives
the same expansion for every finite index type, indexed by `Sym2`.
-/

public section

namespace QuadraticMap

variable {R : Type*} [CommRing R]

/-- A quadratic form on `R³` in terms of its values and polar values on the standard basis. -/
theorem apply_fin_three (Q : QuadraticForm R (Fin 3 → R)) (v : Fin 3 → R) :
    Q v = v 0 ^ 2 * Q (Pi.single 0 1) + v 1 ^ 2 * Q (Pi.single 1 1)
      + v 2 ^ 2 * Q (Pi.single 2 1)
      + v 0 * v 1 * polar Q (Pi.single 0 1) (Pi.single 1 1)
      + v 0 * v 2 * polar Q (Pi.single 0 1) (Pi.single 2 1)
      + v 1 * v 2 * polar Q (Pi.single 1 1) (Pi.single 2 1) := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [QuadraticMap.map_add Q, QuadraticMap.map_smul, smul_eq_mul,
    polar_smul_right, polar_smul_left, polar_add_left]
  ring

end QuadraticMap
