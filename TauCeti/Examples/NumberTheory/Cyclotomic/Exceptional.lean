/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Exceptional
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Checks for exceptional fields

* `ℚ` is exceptional, but `ℚ(i)` is not: exceptionality does not pass to extensions.
* `ℚ(√-7)` is totally imaginary and exceptional, so exceptionality is not the existence of a real
  place.
* `ℚ(√-2)` is totally imaginary, does not contain `i`, and is not exceptional, so exceptionality is
  not the absence of `i`.
* A field of positive characteristic is not exceptional, and neither is `ℝ`, although complex
  conjugation inverts all its roots of unity: the real-place criterion needs a number field.

Weibel's *K-book* (Chapter VI, the remarks following Proposition 2.3) counts `ℝ` among the
exceptional fields; under the definition, which asks for noncyclic Galois groups
`Gal(F(μ_{2^ν}) / F)` at large `ν`, it is not, as these groups have at most two elements.
-/

public section

open NumberField

namespace TauCeti.Examples.CyclotomicExceptional

example : IsExceptional ℚ := .rat

example : ¬ IsExceptional (CyclotomicField 4 ℚ) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  refine IsExceptional.not_of_sqrt_neg_one_mem ⟨IsCyclotomicExtension.zeta 4 ℚ _, ?_⟩
  exact (hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right.symm.trans (sq _)

section SqrtNegSeven

/-- `-7` is not a square, so `QuadraticAlgebra ℚ (-7) 0` is the number field `ℚ(√-7)`. -/
local instance factNotIsSquareNegSeven : Fact (¬ IsSquare (-7 : ℤ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

example : IsTotallyComplex (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0) :=
  QuadraticAlgebra.isTotallyComplex_iff.2 (by norm_num)

example : IsExceptional (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0) := by
  refine IsExceptional.of_odd_discr ?_
  rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one
    (Int.prime_iff_natAbs_prime.2 (by exact Nat.prime_seven)).squarefree (by decide)]
  decide

end SqrtNegSeven

section SqrtNegTwo

/-- `-2` is not a square, so `QuadraticAlgebra ℚ (-2) 0` is the number field `ℚ(√-2)`. -/
local instance factNotIsSquareNegTwo : Fact (¬ IsSquare (-2 : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

example : IsTotallyComplex (QuadraticAlgebra ℚ (-2) 0) :=
  QuadraticAlgebra.isTotallyComplex_iff.2 (by norm_num)

example : ¬ IsSquare (-1 : QuadraticAlgebra ℚ (-2) 0) := by
  rintro ⟨x, hx⟩
  -- `(a + b √-2) ^ 2 = -1` forces `a b = 0`, and then `a ^ 2 = -1` or `2 b ^ 2 = 1`.
  have h1 : -1 = x.re * x.re + -(2 * x.im * x.im) := by
    simpa [QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re hx
  have h2 : 0 = x.re * x.im + x.im * x.re := by
    simpa [QuadraticAlgebra.im_one] using congrArg QuadraticAlgebra.im hx
  rcases mul_eq_zero.1 (by linarith : x.re * x.im = 0) with h | h
  · rw [h] at h1
    have h3 : IsSquare ((2 : ℕ) : ℚ) := ⟨2 * x.im, by push_cast; linear_combination (-2) * h1⟩
    exact Nat.prime_two.prime.not_isSquare (Rat.isSquare_natCast_iff.1 h3)
  · rw [h] at h1
    nlinarith [sq_nonneg x.re]

example : ¬ IsExceptional (QuadraticAlgebra ℚ (-2) 0) :=
  IsExceptional.not_of_sqrt_neg_two_mem
    ⟨QuadraticAlgebra.omega, by rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp⟩

end SqrtNegTwo

example : ¬ IsExceptional (ZMod 3) := IsExceptional.not_of_charP 3 three_ne_zero

/-- The cyclotomic extensions of `ℝ` embed in `ℂ`, so their Galois groups have at most two elements
and are cyclic. -/
example : ¬ IsExceptional ℝ := by
  intro h
  obtain ⟨ν, hν⟩ := h.eventually_not_isCyclic.exists
  refine hν (isCyclic_of_card_dvd_prime (p := 2) ?_)
  have := IsCyclotomicExtension.isGalois {2 ^ ν} ℝ (CyclotomicField (2 ^ ν) ℝ)
  have := IsCyclotomicExtension.finiteDimensional {2 ^ ν} ℝ (CyclotomicField (2 ^ ν) ℝ)
  have hle : Nat.card Gal(CyclotomicField (2 ^ ν) ℝ/ℝ) ≤ 2 := by
    rw [IsGalois.card_aut_eq_finrank]
    exact (LinearMap.finrank_le_finrank_of_injective (f := (IsAlgClosed.lift :
      CyclotomicField (2 ^ ν) ℝ →ₐ[ℝ] ℂ).toLinearMap) (RingHom.injective _)).trans
      Complex.finrank_real_complex.le
  have h0 : 0 < Nat.card Gal(CyclotomicField (2 ^ ν) ℝ/ℝ) := Nat.card_pos
  interval_cases Nat.card Gal(CyclotomicField (2 ^ ν) ℝ/ℝ) <;> simp

end TauCeti.Examples.CyclotomicExceptional
