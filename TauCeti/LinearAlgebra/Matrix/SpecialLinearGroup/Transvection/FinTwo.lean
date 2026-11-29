/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The `2 × 2` transvections as matrix literals

Mathlib's `Matrix.SpecialLinearGroup.transvection hij b` has underlying matrix
`1 + single i j b` (`Matrix.SpecialLinearGroup.transvection_coe`). In size two there are exactly
two transvections, the lower one `!![1, 0; c, 1]` and the upper one `!![1, b; 0, 1]`; this file
states them as matrix literals, so that `simp` reads their entries directly, and relates
upper-right transvections under `Matrix.SpecialLinearGroup.mapGL` to
`Matrix.GeneralLinearGroup.upperRightHom`.

## Main results

* `Matrix.SpecialLinearGroup.coe_transvection_one_zero`: the lower transvection is
  `!![1, 0; c, 1]`.
* `Matrix.SpecialLinearGroup.coe_transvection_zero_one`: the upper transvection is
  `!![1, b; 0, 1]`.
* `Matrix.SpecialLinearGroup.mapGL_transvection_eq_upperRightHom`: `mapGL S` sends an upper-right
  transvection in `SL(2, R)` to `GeneralLinearGroup.upperRightHom (algebraMap R S w)`.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

@[simp]
theorem coe_transvection_one_zero (h : (1 : Fin 2) ≠ 0) (c : R) :
    (transvection h c : Matrix (Fin 2) (Fin 2) R) = !![1, 0; c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transvection_coe]

@[simp]
theorem coe_transvection_zero_one (h : (0 : Fin 2) ≠ 1) (b : R) :
    (transvection h b : Matrix (Fin 2) (Fin 2) R) = !![1, b; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transvection_coe]

/-- Under `mapGL S`, an upper-right transvection in `SL₂(R)` becomes `upperRightHom`. -/
lemma mapGL_transvection_eq_upperRightHom {S : Type*} [CommRing S] [Algebra R S] (w : R) :
    mapGL S (transvection (zero_ne_one' (Fin 2)) w) =
      GeneralLinearGroup.upperRightHom (algebraMap R S w) := by
  apply Units.ext; rw [coe_mapGL_fin_two]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transvection, Matrix.transvection, GeneralLinearGroup.upperRightHom]

end Matrix.SpecialLinearGroup
