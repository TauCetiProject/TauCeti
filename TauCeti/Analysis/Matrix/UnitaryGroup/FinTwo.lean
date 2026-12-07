/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination

/-!
# The unitary matrices of `SL(2, ℂ)`

For `A = !![a, b; c, d] ∈ SL(2, ℂ)` the second column `(b, d)` is nonzero
(`Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two`), and `A` is unitary exactly when
`(b, d)` is a unit vector orthogonal to the first column `(a, c)`
(`Matrix.SpecialLinearGroup.coe_mem_unitaryGroup_iff_fin_two`); the first column is then forced
to be `(conj d, -conj b)`
(`Matrix.SpecialLinearGroup.eq_conj_of_sq_norm_add_sq_norm_eq_one_fin_two`), because the
determinant is one. These facts read the action of a Möbius transformation near `0` off its
second column, which spans the image of `0`.

## Main results

* `Matrix.SpecialLinearGroup.ofReal_sq_norm_add_sq_norm_fin_two`: `|b| ^ 2 + |d| ^ 2` as the
  complex number `b conj b + d conj d`.
* `Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two`: `0 < |b| ^ 2 + |d| ^ 2`.
* `Matrix.SpecialLinearGroup.eq_conj_of_sq_norm_add_sq_norm_eq_one_fin_two`: a matrix of
  `SL(2, ℂ)` whose second column is a unit vector orthogonal to the first is
  `!![conj d, b; -conj b, d]`.
* `Matrix.SpecialLinearGroup.coe_mem_unitaryGroup_iff_fin_two`: the unitary matrices of
  `SL(2, ℂ)` are those whose second column is a unit vector orthogonal to the first.
-/

public section

open ComplexConjugate Matrix

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable (A : SL(2, ℂ))

/-- The squared norm `|b| ^ 2 + |d| ^ 2` of the second column of `!![a, b; c, d]` as the complex
number `b conj b + d conj d`. -/
theorem ofReal_sq_norm_add_sq_norm_fin_two :
    ((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 : ℝ) : ℂ) = A 0 1 * conj (A 0 1) + A 1 1 * conj (A 1 1) := by
  rw [Complex.ofReal_add, Complex.mul_conj', Complex.mul_conj', Complex.ofReal_pow,
    Complex.ofReal_pow]

/-- The determinant of `!![a, b; c, d] ∈ SL(2, ℂ)`: `a d - b c = 1`. -/
private theorem det_eq_one : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := A.property
  rwa [det_fin_two] at h

/-- The second column `(b, d)` of a matrix of `SL(2, ℂ)` is nonzero: `0 < |b| ^ 2 + |d| ^ 2`. -/
theorem sq_norm_add_sq_norm_pos_fin_two : 0 < ‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 := by
  by_contra h
  have hb : A 0 1 = 0 := by
    rw [← norm_eq_zero]
    nlinarith [sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 1 1‖, norm_nonneg (A 0 1)]
  have hd : A 1 1 = 0 := by
    rw [← norm_eq_zero]
    nlinarith [sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 1 1‖, norm_nonneg (A 1 1)]
  simpa [hb, hd] using det_eq_one A

variable {A}

/-- A matrix `!![a, b; c, d]` of `SL(2, ℂ)` whose second column `(b, d)` is a unit vector
orthogonal to its first column `(a, c)` is `!![conj d, b; -conj b, d]`. -/
theorem eq_conj_of_sq_norm_add_sq_norm_eq_one_fin_two (hN : ‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 = 1)
    (hκ : A 0 0 * conj (A 0 1) + A 1 0 * conj (A 1 1) = 0) :
    A 0 0 = conj (A 1 1) ∧ A 1 0 = -conj (A 0 1) := by
  have hN' : A 0 1 * conj (A 0 1) + A 1 1 * conj (A 1 1) = 1 := by
    rw [← ofReal_sq_norm_add_sq_norm_fin_two, hN, Complex.ofReal_one]
  have hdet := det_eq_one A
  constructor
  · linear_combination -A 0 0 * hN' + A 0 1 * hκ + conj (A 1 1) * hdet
  · linear_combination -A 1 0 * hN' + A 1 1 * hκ - conj (A 0 1) * hdet

/-- **The unitary matrices of `SL(2, ℂ)`.** A matrix `!![a, b; c, d]` of `SL(2, ℂ)` is unitary
exactly when its second column `(b, d)` is a unit vector orthogonal to its first column `(a, c)`.
-/
theorem coe_mem_unitaryGroup_iff_fin_two :
    (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ ↔
      ‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 = 1 ∧ A 0 0 * conj (A 0 1) + A 1 0 * conj (A 1 1) = 0 := by
  rw [mem_unitaryGroup_iff']
  constructor
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, RCLike.star_def,
      one_apply_eq, one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h11 h10
    refine ⟨?_, ?_⟩
    · apply Complex.ofReal_injective
      rw [ofReal_sq_norm_add_sq_norm_fin_two, Complex.ofReal_one]
      linear_combination h11
    · linear_combination h10
  · rintro ⟨hN, hκ⟩
    obtain ⟨ha, hc⟩ := eq_conj_of_sq_norm_add_sq_norm_eq_one_fin_two hN hκ
    have hN' : A 0 1 * conj (A 0 1) + A 1 1 * conj (A 1 1) = 1 := by
      rw [← ofReal_sq_norm_add_sq_norm_fin_two, hN, Complex.ofReal_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, star_apply,
        RCLike.star_def, Fin.sum_univ_two, ha, hc, RingHomCompTriple.comp_apply, RingHom.id_apply,
        map_neg, mul_neg, neg_mul, neg_neg, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
        one_apply_eq, one_apply_ne] <;>
      first | linear_combination hN' | ring

end Matrix.SpecialLinearGroup

