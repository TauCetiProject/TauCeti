/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The real basis `(i, 1)` of `ℂ`

`Complex.basisIOne` is the basis `(i, 1)` of `ℂ` over `ℝ`, the reordering of Mathlib's
`Complex.basisOneI`. The coordinates of `z` in it are `(im z, re z)`
(`Complex.coe_basisIOne_repr`). In this basis multiplication by `a + b i` has the matrix
`[[a, b], [-b, a]]`.
-/

public section

namespace Complex

/-- The basis `(i, 1)` of `ℂ` over `ℝ`. -/
noncomputable def basisIOne : Module.Basis (Fin 2) ℝ ℂ :=
  basisOneI.reindex (Equiv.swap 0 1)

/-- The coordinates of `z` in the basis `(i, 1)` are its imaginary and real parts. -/
@[simp]
theorem coe_basisIOne_repr (z : ℂ) : ⇑(basisIOne.repr z) = ![z.im, z.re] := by
  ext i
  fin_cases i <;> simp [basisIOne]

/-- The first vector of `Complex.basisIOne` is `i`. -/
@[simp]
theorem basisIOne_zero : basisIOne 0 = I := by simp [basisIOne]

/-- The second vector of `Complex.basisIOne` is `1`. -/
@[simp]
theorem basisIOne_one : basisIOne 1 = 1 := by simp [basisIOne]

end Complex

end
