/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Dual
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry
import TauCeti.NumberTheory.SumTwoSquares

/-!
# Hermitian lines over `ℚ(i)`: `⟨1⟩ ≇ ⟨3⟩`

Over `E = ℚ(i)`, modelled as `QuadraticAlgebra ℚ (-1) 0` with its conjugation, let `⟨a⟩` be the
hermitian line `E` with the form `star x * a * y` (`TauCeti.SignedHermitianSpace.line`). Two lines
`⟨a⟩`, `⟨b⟩` are isometric exactly when `a / b` is a norm. Here:

* `3` is not a sum of two rational squares (a sum of two rational squares has even valuation at
  every prime `≡ 3 mod 4`, `Rat.even_padicValRat_sq_add_sq`, while `3` has valuation `1` at `3`),
  so `3` is not a norm from `ℚ(i)`;
* hence `⟨1⟩` and `⟨3⟩` are not isometric over `ℚ(i)`;
* and their trace forms `x² + y²` and `3x² + 3y²` are not equivalent over `ℚ`, since the second
  represents `3` and the first does not.

This illustrates Jacobson's theorem that hermitian forms over a quadratic extension are classified
by their trace forms: here both the lines and their trace forms are inequivalent.
-/

public section

open TauCeti SignedHermitianSpace

namespace TauCeti.GaussianJacobsonExamples

/-- `-1` is not a square in `ℚ`, so `QuadraticAlgebra ℚ (-1) 0` is the field `ℚ(i)`. -/
local instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩

/-- The Gaussian rationals `ℚ(i)`. -/
abbrev E : Type := QuadraticAlgebra ℚ (-1) 0

/-- `3` is not a norm from `ℚ(i)`. -/
theorem norm_ne_three (x : E) : QuadraticAlgebra.norm x ≠ 3 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hv := Rat.even_padicValRat_sq_add_sq x.re x.im Nat.prime_three rfl
  rw [show x.re ^ 2 + x.im ^ 2 = 3 by linear_combination h,
    show (3 : ℚ) = (3 : ℕ) by norm_num, padicValRat.self (by norm_num)] at hv
  exact Int.not_even_one hv

/-- The hermitian line `⟨a⟩` over `ℚ(i)`, for a nonzero rational `a`. -/
noncomputable abbrev lineQ (a : ℚ) (ha : a ≠ 0) : SignedHermitianSpace E E (starRingEnd E) 1 :=
  line (a : E) (by simp) (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast ha))

/-- **`⟨1⟩` and `⟨3⟩` are not isometric over `ℚ(i)`**, since `3` is not a norm. -/
theorem not_equivalent_lineQ_one_three :
    ¬ Equivalent (lineQ 1 one_ne_zero) (lineQ 3 three_ne_zero) := by
  intro hequiv
  obtain ⟨e⟩ := hequiv.nonempty
  set c := e 1
  have he : ∀ x : E, e x = x * c := fun x ↦ by
    rw [show e x = e (x • 1) by rw [smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  have h := e.map_app 1 1
  rw [he, one_mul, line_form_apply, line_form_apply] at h
  have hs : star (3 : E) = 3 := by ext <;> simp
  have h3 : ((3 : ℚ) : E) = 3 := by norm_num
  rw [h3] at h
  simp only [star_one, mul_one, Rat.cast_one] at h
  apply norm_ne_three (3 * c)
  apply (algebraMap ℚ E).injective
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, star_mul', hs, map_ofNat]
  linear_combination 3 * h

/-- **The trace forms `x² + y²` and `3x² + 3y²` are not equivalent over `ℚ`**: the second
represents `3` and the first does not. -/
theorem not_equivalent_weightedSumSquares_one_three :
    ¬ (QuadraticMap.weightedSumSquares ℚ ![(1 : ℚ), 1]).Equivalent
      (QuadraticMap.weightedSumSquares ℚ ![(3 : ℚ), 3]) := by
  rintro ⟨e⟩
  have h := e.symm.map_app ![1, 0]
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, one_mul] at h
  apply norm_ne_three ⟨e.symm ![1, 0] 0, e.symm ![1, 0] 1⟩
  rw [QuadraticAlgebra.norm_def]
  linear_combination h

end TauCeti.GaussianJacobsonExamples
