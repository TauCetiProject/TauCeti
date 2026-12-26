/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The `2 × 2` transvections as matrix literals

Mathlib's `Matrix.SpecialLinearGroup.transvection hij b` has underlying matrix
`1 + single i j b` (`Matrix.SpecialLinearGroup.transvection_coe`). In size two there are exactly
two transvections, the lower one `!![1, 0; c, 1]` and the upper one `!![1, b; 0, 1]`; this file
states them as matrix literals, so that `simp` reads their entries directly.

## Main results

* `Matrix.SpecialLinearGroup.coe_transvection_one_zero`: the lower transvection is
  `!![1, 0; c, 1]`.
* `Matrix.SpecialLinearGroup.coe_transvection_zero_one`: the upper transvection is
  `!![1, b; 0, 1]`.
* `Matrix.SpecialLinearGroup.mul_transvection_zero_one_mul_inv`: conjugation by an upper
  triangular matrix rescales the upper transvections by the square of its upper left entry.
* `Matrix.SpecialLinearGroup.mapGL_transvection_zero_one`: the image in `GL(2, S)` of the upper
  transvection is Mathlib's translation `Matrix.GeneralLinearGroup.upperRightHom`.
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

/-- Conjugation by an upper triangular matrix `g = (a, b; 0, d)` of `SL₂(R)` rescales the upper
transvections by `a²`. -/
theorem mul_transvection_zero_one_mul_inv (h : (0 : Fin 2) ≠ 1) {g : SpecialLinearGroup (Fin 2) R}
    (hg : g 1 0 = 0) (t : R) :
    g * transvection h t * g⁻¹ = transvection h (g 0 0 ^ 2 * t) := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hdet
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hg]
  linear_combination (-(g 0 0 * t)) * hdet

/-- For an `R`-algebra `S`, the image in `GL(2, S)` of the transvection `!![1, b; 0, 1]` is
Mathlib's translation `Matrix.GeneralLinearGroup.upperRightHom` by the image of `b` in `S`. -/
theorem mapGL_transvection_zero_one {S : Type*} [CommRing S] [Algebra R S] (b : R) :
    mapGL S (transvection (zero_ne_one' (Fin 2)) b) =
      GeneralLinearGroup.upperRightHom (algebraMap R S b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Matrix.SpecialLinearGroup
