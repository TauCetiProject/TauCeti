/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# A `3 × 3` determinant of rows that are differences of multiples

For vectors `p, q, r, s` of `R³` over a commutative ring `R`, the determinant with rows
`α • p - β • q`, `γ • q - δ • r` and `ε • r - ζ • s` expands into four products, since the terms
with a repeated row vanish. This expansion computes the determinant of three meets
`(a × b) × (c × d)` of lines in the projective plane.

## Main statements

* `Matrix.det_of_smul_sub_smul`: the expansion.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The determinant with rows `α • p - β • q`, `γ • q - δ • r`, `ε • r - ζ • s`, expanded by
multilinearity: the terms with a repeated row vanish. -/
theorem det_of_smul_sub_smul (p q r s : Fin 3 → R) (α β γ δ ε ζ : R) :
    det (of ![α • p - β • q, γ • q - δ • r, ε • r - ζ • s]) =
      α * γ * ε * det (of ![p, q, r]) - α * γ * ζ * det (of ![p, q, s])
        + α * δ * ζ * det (of ![p, r, s]) - β * δ * ζ * det (of ![q, r, s]) := by
  simp only [det_fin_three, of_apply, cons_val', Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    cons_val_fin_one, cons_val_zero, cons_val_one, cons_val]
  ring

end Matrix
